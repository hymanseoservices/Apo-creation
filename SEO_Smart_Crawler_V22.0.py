import os
import re
import csv
import time
import copy
from datetime import datetime
from urllib.parse import urljoin, urlparse, urldefrag, urlunparse
from collections import Counter
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry


import requests
from bs4 import BeautifulSoup
from openpyxl import Workbook
from openpyxl.styles import Font, PatternFill


# =====================================================
# SMART BACKLINK & CONTACT EXTRACTOR
# VERSION 4.0 (PROFESSIONAL EDITION)
# =====================================================


VERSION = "4.0"


REQUEST_DELAY = 1.0


MAX_CONTACT_PAGES = 8


HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/124.0.0.0 Safari/537.36"
    ),
    "Accept-Language": "en-US,en;q=0.9"
}


SOCIAL_DOMAINS = {
    "instagram.com", "tiktok.com", "facebook.com",
    "twitter.com", "x.com", "linkedin.com",
    "youtube.com", "youtu.be", "pinterest.com",
    "reddit.com", "medium.com", "substack.com",
    "t.me", "telegram.me", "wa.me",
    "whatsapp.com", "threads.net"
}


SKIP_PATHS = {
    "about", "about-us", "contact", "contact-us",
    "privacy-policy", "terms-and-conditions",
    "terms-of-service", "advertise", "write-for-us",
    "login", "register", "search", "feed",
    "author", "authors", "tag", "category",
    "cart", "checkout", "account", "my-account"
}


SKIP_PREFIXES = (
    "category/", "tag/", "author/", "wp-content/",
    "wp-json/", "page/", "feed/", "search/"
)


# =====================================================
# ARTICLE CONTENT SELECTORS
# =====================================================


ARTICLE_CONTENT_SELECTORS = [
    "article .entry-content", "article .post-content",
    "article .article-content", "article .td-post-content",
    "article .content-inner", ".td-post-content",
    ".elementor-widget-theme-post-content", ".entry-content",
    ".post-content", ".article-content", ".article-body",
    ".story-body", ".single-post-content", ".blog-post-content",
    ".post-body", "main article"
]


# Elements that must NOT be scanned for backlinks.
EXCLUDE_SELECTORS = [
    "header", "footer", "nav", "aside",
    ".sidebar", "#sidebar", ".widget", ".widgets",
    ".advertisement", ".advert", ".ads", ".ad",
    ".ad-container", ".ad-wrapper", ".google-auto-placed",
    ".adsbygoogle", "[id*='google_ads']", "[class*='advertisement']",
    "[class*='ad-container']", "[class*='adsbygoogle']",
    "[class*='sponsored']", ".sponsored", ".related-posts",
    ".related-articles", ".related-content", ".similar-posts",
    ".similar-articles", ".recommended-posts", ".recommended-articles",
    ".popular-posts", ".recent-posts", ".more-stories",
    ".post-navigation", ".navigation", ".pagination",
    ".breadcrumbs", ".breadcrumb", ".share-buttons",
    ".social-share", ".social-sharing", ".sharing",
    ".author-box", ".author-bio", ".post-author",
    ".comments", "#comments", ".comment-list",
    ".newsletter", ".subscription", ".popup", ".modal",
    ".cookie-notice", ".cookie-banner", ".sticky-banner",
    ".wp-block-embed", ".embed-container", ".video-container"
]


EXCLUDE_KEYWORDS = (
    "advert", "adsbygoogle", "sponsor",
    "related-post", "related-article",
    "similar-post", "similar-article",
    "recommended", "popular-post",
    "recent-post", "post-navigation",
    "social-share", "share-button",
    "author-bio", "author-box",
    "newsletter", "subscription",
    "comment", "cookie-banner",
    "popup", "modal", "sidebar",
    "breadcrumb", "pagination"
)




# =====================================================
# SESSION WITH RETRIES
# =====================================================


SESSION = requests.Session()
SESSION.headers.update(HEADERS)


retry = Retry(
    total=3,
    backoff_factor=1,
    status_forcelist=[429, 500, 502, 503, 504],
    allowed_methods=["GET"]
)


adapter = HTTPAdapter(max_retries=retry)


SESSION.mount("http://", adapter)
SESSION.mount("https://", adapter)




# =====================================================
# URL UTILITIES
# =====================================================


def normalize_url(url):
    if not url:
        return None


    url = urldefrag(url.strip())[0]
    parsed = urlparse(url)


    if parsed.scheme not in ("http", "https"):
        return None
    if not parsed.netloc:
        return None


    tracking = (
        "utm_source", "utm_medium", "utm_campaign",
        "utm_term", "utm_content", "fbclid", "gclid"
    )


    query_parts = []
    for item in parsed.query.split("&"):
        if not item:
            continue
        key = item.split("=")[0].lower()
        if key not in tracking:
            query_parts.append(item)


    return urlunparse((
        parsed.scheme.lower(),
        parsed.netloc.lower(),
        parsed.path.rstrip("/") or "/",
        "",
        "&".join(query_parts),
        ""
    ))




def is_same_domain(domain, base_domain):
    domain = domain.lower().removeprefix("www.")
    base_domain = base_domain.lower().removeprefix("www.")
    return domain == base_domain or domain.endswith("." + base_domain)




def is_social(domain):
    domain = domain.lower().removeprefix("www.")
    return any(domain == social or domain.endswith("." + social) for social in SOCIAL_DOMAINS)




def get_page_url(category_url, page_number):
    if page_number == 1:
        return category_url
    parsed = urlparse(category_url)
    path = parsed.path.rstrip("/")
    return urlunparse((parsed.scheme, parsed.netloc, f"{path}/page/{page_number}/", "", "", ""))




def safe_filename(text, max_len=100):
    text = re.sub(r"[^a-zA-Z0-9_-]", "_", text)
    return text[:max_len].strip("_") or "file"




# =====================================================
# WEBSITE FETCHING
# =====================================================


def get_soup(url):
    time.sleep(REQUEST_DELAY)
    response = SESSION.get(url, timeout=30, allow_redirects=True)
    response.raise_for_status()
    return BeautifulSoup(response.text, "html.parser")




# =====================================================
# CATEGORY ARTICLE DETECTION
# =====================================================


def is_article_candidate(url, category_url, base_domain):
    parsed = urlparse(url)
    if parsed.scheme not in ("http", "https"):
        return False
    if not is_same_domain(parsed.netloc, base_domain):
        return False


    path = parsed.path.strip("/").lower()
    if not path:
        return False
    if path in SKIP_PATHS:
        return False
    if path.startswith(SKIP_PREFIXES):
        return False
    if "/page/" in path:
        return False
    if "/tag/" in path or "/category/" in path:
        return False
    if parsed.query and any(x in parsed.query.lower() for x in ("paged=", "page=", "s=")):
        return False
    if path == urlparse(category_url).path.strip("/").lower():
        return False


    return True




def is_inside_excluded_area(tag):
    for parent in [tag] + list(tag.parents):
        if not getattr(parent, "attrs", None):
            continue
        if parent.name in ("header", "footer", "nav", "aside"):
            return True


        element_info = " ".join([
            str(parent.get("id", "")),
            " ".join(parent.get("class", []))
        ]).lower()


        if any(keyword in element_info for keyword in EXCLUDE_KEYWORDS):
            return True


    return False




def get_articles_from_page(page_url, category_url):
    print(f"\nScanning category page: {page_url}")
    try:
        soup = get_soup(page_url)
    except Exception as error:
        print("Category page error:", error)
        return set()


    base_domain = urlparse(category_url).netloc
    articles = set()


    containers = []
    for selector in ["main", "#main", ".site-main", ".content-area", ".archive", ".category", ".posts", "body"]:
        container = soup.select_one(selector)
        if container and container not in containers:
            containers.append(container)


    for container in containers:
        for tag in container.find_all("a", href=True):
            if is_inside_excluded_area(tag):
                continue


            href = tag.get("href", "").strip()
            if not href:
                continue


            full_url = normalize_url(urljoin(page_url, href))
            if not full_url:
                continue


            if is_article_candidate(full_url, category_url, base_domain):
                articles.add(full_url)


    return articles




# =====================================================
# CATEGORY PAGINATION
# =====================================================


def discover_articles(category_url, page_limit):
    all_articles = set()
    print("\n========================================")
    print("CATEGORY ARTICLE DISCOVERY STARTED")
    print("========================================")


    for page_number in range(1, page_limit + 1):
        page_url = get_page_url(category_url, page_number)
        print(f"\nCATEGORY PAGE {page_number}/{page_limit}")


        articles = get_articles_from_page(page_url, category_url)


        if not articles:
            print("No new articles found on this page.")
            continue


        new_articles = articles - all_articles
        all_articles.update(articles)


        print("Articles found:", len(articles))
        print("New articles:", len(new_articles))
        print("Total unique articles:", len(all_articles))


    return sorted(all_articles)




# =====================================================
# STRICT ARTICLE CONTENT DETECTION
# =====================================================


def get_article_container(soup):
    for selector in ARTICLE_CONTENT_SELECTORS:
        containers = soup.select(selector)
        for container in containers:
            text = container.get_text(" ", strip=True)
            if len(text) < 100:
                continue
            if not (container.find("p") or container.find("h2") or container.find("h3")):
                continue
            return container
    return None




# =====================================================
# CLEAN ARTICLE CONTENT
# =====================================================


def clean_article_container(container):
    cleaned = copy.copy(container)


    for selector in EXCLUDE_SELECTORS:
        try:
            for element in cleaned.select(selector):
                element.decompose()
        except Exception:
            continue


    for element in list(cleaned.find_all(True)):
        element_info = " ".join([
            str(element.get("id", "")),
            " ".join(element.get("class", []))
        ]).lower()


        if any(keyword in element_info for keyword in EXCLUDE_KEYWORDS):
            element.decompose()


    return cleaned




# =====================================================
# EXTRACT BACKLINKS WITH ANCHOR TEXT & DOFOLLOW
# =====================================================


def extract_backlinks_with_anchor(article_url):
    try:
        soup = get_soup(article_url)
        container = get_article_container(soup)


        if container is None:
            return [], ("Main article content could not be detected.")


        container = clean_article_container(container)
        base_domain = urlparse(article_url).netloc
       
        links_data = []


        for tag in container.find_all("a", href=True):
            if is_inside_excluded_area(tag):
                continue


            href = tag.get("href", "").strip()
            if not href or href.startswith(("#", "mailto:", "tel:", "javascript:", "data:")):
                continue


            full_url = normalize_url(urljoin(article_url, href))
            if not full_url:
                continue


            domain = urlparse(full_url).netloc
            if not domain:
                continue


            if is_same_domain(domain, base_domain):
                continue
            if is_social(domain):
                continue


            anchor_text = tag.get_text(" ", strip=True) or "[Image/No Text]"
           
            rel_attr = tag.get("rel", [])
            if isinstance(rel_attr, str):
                rel_attr = rel_attr.split()
            is_nofollow = any("nofollow" in r.lower() for r in rel_attr)
            link_type = "NoFollow" if is_nofollow else "DoFollow"


            links_data.append({
                "url": full_url,
                "anchor": anchor_text,
                "domain": domain.lower().removeprefix("www."),
                "type": link_type
            })


        # Unique links per article
        unique_links = {link['url']: link for link in links_data}.values()
        return list(unique_links), None


    except Exception as error:
        return [], str(error)




# =====================================================
# PROGRESS BAR
# =====================================================


def print_progress_bar(iteration, total, prefix='', suffix='', length=40):
    percent = ("{0:.1f}").format(100 * (iteration / float(total)))
    filled_length = int(length * iteration // total)
    bar = '█' * filled_length + '-' * (length - filled_length)
    print(f'\r{prefix} |{bar}| {percent}% {suffix}', end='\r')
    if iteration == total:
        print()




# =====================================================
# BACKLINK OUTPUT FOLDER
# =====================================================


def create_output_folder(category_url):
    parsed = urlparse(category_url)
    domain = parsed.netloc.lower().removeprefix("www.")
    slug = parsed.path.strip("/").split("/")[-1]


    if not slug:
        slug = "website"


    safe_name = re.sub(r"[^a-zA-Z0-9_-]", "_", f"{domain}_{slug}")


    output_root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "Extracted_Backlinks")
    os.makedirs(output_root, exist_ok=True)


    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    folder = os.path.join(output_root, f"{safe_name}_{timestamp}")
    os.makedirs(folder, exist_ok=True)


    per_article_folder = os.path.join(folder, "per_article_excel_files")
    os.makedirs(per_article_folder, exist_ok=True)


    return folder, per_article_folder




# =====================================================
# SAVE PER-ARTICLE EXCEL
# =====================================================


def save_single_article_excel(article_url, links_list, per_article_folder):
    if not links_list:
        return None
   
    parsed = urlparse(article_url)
    slug = parsed.path.strip("/").split("/")[-1] or "index"
    file_path = os.path.join(per_article_folder, safe_filename(slug) + ".xlsx")


    # Handle duplicate filenames
    base, ext = os.path.splitext(file_path)
    counter = 1
    while os.path.exists(file_path):
        file_path = f"{base}_{counter}{ext}"
        counter += 1


    wb = Workbook()
    ws = wb.active
    ws.title = "Backlinks"


    header_font = Font(bold=True, color="FFFFFF")
    header_fill = PatternFill(start_color="4F81BD", end_color="4F81BD", fill_type="solid")


    headers = ["Anchor Text", "Backlink URL", "Target Domain", "Link Type"]
    ws.append(headers)
    for col_num, header in enumerate(headers, 1):
        cell = ws.cell(row=1, column=col_num)
        cell.font = header_font
        cell.fill = header_fill


    for link in links_list:
        ws.append([link["anchor"], link["url"], link["domain"], link["type"]])


    ws.column_dimensions['A'].width = 40
    ws.column_dimensions['B'].width = 60
    ws.column_dimensions['C'].width = 25
    ws.column_dimensions['D'].width = 15


    wb.save(file_path)
    return file_path




# =====================================================
# SAVE GLOBAL FILES (COMBINED)
# =====================================================


def save_global_txt(backlinks, folder):
    file_path = os.path.join(folder, "all_backlinks.txt")
    with open(file_path, "w", encoding="utf-8") as file:
        for link in backlinks:
            file.write(link + "\n")
    return file_path


def save_global_csv(records, folder):
    file_path = os.path.join(folder, "all_backlinks_master.csv")
    with open(file_path, "w", newline="", encoding="utf-8-sig") as file:
        writer = csv.writer(file)
        writer.writerow(["Source Article URL", "Anchor Text", "Backlink URL", "Target Domain", "Link Type"])
        for record in records:
            writer.writerow([record["article"], record["anchor"], record["url"], record["domain"], record["type"]])
    return file_path


def save_article_report(articles, failed_articles, folder):
    file_path = os.path.join(folder, "articles_scanned.txt")
    with open(file_path, "w", encoding="utf-8") as file:
        file.write("SUCCESSFULLY SCANNED ARTICLES\n" + "=" * 50 + "\n")
        for article in articles:
            file.write(article + "\n")


        file.write("\nFAILED / UNCERTAIN ARTICLES\n" + "=" * 50 + "\n")
        for article, error in failed_articles:
            file.write(article + "\nError: " + error + "\n\n")
    return file_path


def save_report(category_url, page_limit, article_count, backlink_count, failed_count, folder):
    file_path = os.path.join(folder, "extraction_report.txt")
    with open(file_path, "w", encoding="utf-8") as file:
        file.write("SMART BACKLINK EXTRACTOR REPORT\n" + "=" * 45 + "\n\n")
        file.write(f"Category URL: {category_url}\n")
        file.write(f"Category pages requested: {page_limit}\n")
        file.write(f"Articles scanned: {article_count}\n")
        file.write(f"Unique backlinks: {backlink_count}\n")
        file.write(f"Failed/uncertain articles: {failed_count}\n")
        file.write("\nExtraction date: " + datetime.now().strftime("%Y-%m-%d %H:%M:%S") + "\n")
    return file_path




# =====================================================
# MAIN BACKLINK EXTRACTOR
# =====================================================


def run_backlink_extractor():
    print("\n" + "=" * 55)
    print("       PROFESSIONAL BACKLINK EXTRACTOR")
    print("                VERSION", VERSION)
    print("=" * 55)


    category_url = input("\nPaste Category URL (e.g., https://site.com/blog/): ").strip()
    if not category_url:
        return
    if not category_url.startswith(("http://", "https://")):
        category_url = "https://" + category_url
    category_url = normalize_url(category_url)


    try:
        page_limit = int(input("\nHow many CATEGORY PAGES should be scanned? "))
    except ValueError:
        print("Invalid number.")
        return


    output_folder, per_article_folder = create_output_folder(category_url)


    print("\n[Step 1] Discovering Articles...")
    articles = discover_articles(category_url, page_limit)
   
    if not articles:
        print("\nNo articles found. Check the URL.")
        return


    print(f"\n[Step 2] Crawling {len(articles)} Articles (Sequential Mode)...")
   
    all_records = []
    successful_articles = []
    failed_articles = []


    print_progress_bar(0, len(articles), prefix='Progress:', suffix='Complete', length=40)


    for index, article_url in enumerate(articles, 1):
        links_list, error = extract_backlinks_with_anchor(article_url)


        if error:
            failed_articles.append((article_url, error))
        else:
            successful_articles.append(article_url)
            if links_list:
                save_single_article_excel(article_url, links_list, per_article_folder)
                for link in links_list:
                    all_records.append({
                        "article": article_url,
                        "anchor": link["anchor"],
                        "url": link["url"],
                        "domain": link["domain"],
                        "type": link["type"]
                    })


        print_progress_bar(index, len(articles), prefix=f'Progress ({index}/{len(articles)}):', suffix='Complete', length=40)


    # Save Globals
    unique_urls = set(r["url"] for r in all_records)
    save_global_txt(sorted(unique_urls), output_folder)
    save_global_csv(all_records, output_folder)
    save_article_report(successful_articles, failed_articles, output_folder)
    save_report(category_url, page_limit, len(successful_articles), len(unique_urls), len(failed_articles), output_folder)


    # FINAL SUMMARY
    total_links = len(all_records)
    dofollow_count = sum(1 for r in all_records if r["type"] == "DoFollow")
    nofollow_count = total_links - dofollow_count
    domain_counts = Counter(r["domain"] for r in all_records)
    top_domains = domain_counts.most_common(5)


    print("\n" + "=" * 55)
    print("          EXTRACTION COMPLETED - SUMMARY")
    print("=" * 55)
    print(f"Articles Discovered : {len(articles)}")
    print(f"Articles Scanned    : {len(successful_articles)}")
    print(f"Failed Articles     : {len(failed_articles)}")
    print(f"Total External Links: {total_links}")
    print(f"  - DoFollow Links  : {dofollow_count}")
    print(f"  - NoFollow Links  : {nofollow_count}")
   
    if top_domains:
        print("\nTop 5 Link Domains:")
        for dom, count in top_domains:
            print(f"  - {dom} ({count} links)")


    print("\nFiles Saved In:")
    print(output_folder)
    print(" - per_article_excel_files/ (Professional Excel sheets)")
    print(" - all_backlinks_master.csv (Master report)")
    print("\n" + "=" * 55)




# =====================================================
# FEATURE 2: PUBLIC BUSINESS CONTACT EXTRACTOR (FULL ORIGINAL)
# =====================================================


CONTACT_ROLE_PREFIXES = {
    "info", "contact", "hello", "support", "sales", "office",
    "admin", "enquiries", "inquiries", "service", "help",
    "marketing", "business", "press", "media", "partnerships"
}


CONTACT_PAGE_KEYWORDS = (
    "contact", "about", "impressum", "get-in-touch", "support"
)


def decode_obfuscated_email_text(text):
    text = text or ""
    replacements = [
        (r"\s*\[\s*at\s*\]\s*", "@"), (r"\s*\(\s*at\s*\)\s*", "@"),
        (r"\s+at\s+", "@"), (r"\s*\[\s*dot\s*\]\s*", "."),
        (r"\s*\(\s*dot\s*\)\s*", "."), (r"\s+dot\s+", "."), (r"\s*@\s*", "@")
    ]
    for pattern, replacement in replacements:
        text = re.sub(pattern, replacement, text, flags=re.IGNORECASE)
    return text


def extract_role_emails(text):
    decoded = decode_obfuscated_email_text(text)
    pattern = r"[A-Z0-9._%+-]+@[A-Z0-9.-]+\.[A-Z]{2,}"
    candidates = set(re.findall(pattern, decoded, flags=re.IGNORECASE))
    results = set()
    for email in candidates:
        email = email.strip(".,;:()[]{}<>\"'").lower()
        if len(email) > 254 or ".." in email: continue
        if email.split("@", 1)[0] in CONTACT_ROLE_PREFIXES:
            results.add(email)
    return sorted(results)


def extract_public_phone_numbers(text):
    pattern = r"(?<!\w)(?:\+?\d[\d\s().-]{6,}\d)(?!\w)"
    results = set()
    for candidate in re.findall(pattern, text or ""):
        candidate = re.sub(r"\s+", " ", candidate).strip(" .,-")
        digits = re.sub(r"\D", "", candidate)
        if 8 <= len(digits) <= 15: results.add(candidate)
    return sorted(results)


def get_contact_page_candidates(home_url, soup):
    candidates = []
    home_domain = urlparse(home_url).netloc
    for tag in soup.find_all("a", href=True):
        href = tag.get("href", "").strip()
        label = (tag.get_text(" ", strip=True) + " " + href).lower()
        if not any(word in label for word in CONTACT_PAGE_KEYWORDS): continue
        full_url = normalize_url(urljoin(home_url, href))
        if full_url and is_same_domain(urlparse(full_url).netloc, home_domain):
            candidates.append(full_url)
    for path in ("/contact/", "/contact-us/", "/about/", "/about-us/", "/impressum/", "/support/"):
        candidates.append(normalize_url(urljoin(home_url.rstrip("/") + "/", path.lstrip("/"))))
    unique, seen = [], set()
    for candidate in candidates:
        if candidate and candidate not in seen:
            seen.add(candidate)
            unique.append(candidate)
    return unique[:MAX_CONTACT_PAGES]


def collect_contact_data_from_html(html):
    soup = BeautifulSoup(html, "html.parser")
    page_text = soup.get_text(" ", strip=True)
    emails = set(extract_role_emails(page_text))
    phones = set(extract_public_phone_numbers(page_text))
    for tag in soup.find_all("a", href=True):
        href = tag.get("href", "").strip()
        lower_href = href.lower()
        if lower_href.startswith("mailto:"):
            emails.update(extract_role_emails(href[7:].split("?", 1)[0]))
        elif lower_href.startswith("tel:"):
            number = href[4:].strip()
            if 8 <= len(re.sub(r"\D", "", number)) <= 15:
                phones.add(number)
    return emails, phones, soup


def scan_one_business_website(website_url):
    emails, phones, pages_checked, social_urls = set(), set(), [], set()
    try:
        time.sleep(REQUEST_DELAY)
        homepage_response = SESSION.get(website_url, timeout=30, allow_redirects=True)
        homepage_response.raise_for_status()
        final_home_url = homepage_response.url
        page_emails, page_phones, homepage_soup = collect_contact_data_from_html(homepage_response.text)
        emails.update(page_emails)
        phones.update(page_phones)
        pages_checked.append(final_home_url)
       
        for tag in homepage_soup.find_all("a", href=True):
            social_url = urljoin(final_home_url, tag["href"].strip())
            if is_social(urlparse(social_url).netloc):
                social_urls.add(social_url)
       
        contact_pages = get_contact_page_candidates(final_home_url, homepage_soup)
        for page_url in contact_pages:
            if len(pages_checked) >= MAX_CONTACT_PAGES + 1: break
            if page_url.rstrip("/") == final_home_url.rstrip("/"): continue
            try:
                page_soup = get_soup(page_url)
                page_emails, page_phones, _ = collect_contact_data_from_html(str(page_soup))
                emails.update(page_emails)
                phones.update(page_phones)
                pages_checked.append(page_url)
            except Exception:
                continue
        return sorted(emails), sorted(phones), pages_checked, sorted(social_urls), None
    except Exception as error:
        return [], [], pages_checked, sorted(social_urls), str(error)


def load_website_urls(list_path):
    websites = []
    extension = os.path.splitext(list_path)[1].lower()
    if extension == ".csv":
        with open(list_path, "r", newline="", encoding="utf-8-sig", errors="ignore") as file:
            reader = csv.reader(file)
            for row in reader:
                if not row: continue
                value = row[0].strip()
                if value.lower() in {"url", "website", "website url", "domain"}: continue
                if not value.startswith(("http://", "https://")): value = "https://" + value
                if urlparse(value).netloc: websites.append(value)
    else:
        with open(list_path, "r", encoding="utf-8-sig", errors="ignore") as file:
            for line in file:
                value = line.strip()
                if not value or value.startswith("#"): continue
                if not value.startswith(("http://", "https://")): value = "https://" + value
                if urlparse(value).netloc: websites.append(value)
    return list(dict.fromkeys(websites))


def run_business_contact_extractor():
    print("\n" + "=" * 55)
    print("       PUBLIC BUSINESS CONTACT EXTRACTOR")
    print("=" * 55)
    print("Input: TXT or CSV file containing one website per line/row.")
   
    list_name = input("\nEnter list filename (e.g. websites.txt): ").strip().strip('"')
    if not list_name: return
   
    list_path = list_name if os.path.isabs(list_name) else os.path.join(os.path.dirname(os.path.abspath(__file__)), list_name)
    if not os.path.isfile(list_path):
        print("File not found:", list_path); return
       
    websites = load_website_urls(list_path)
    if not websites: return


    print("\nWebsites loaded:", len(websites))
    print("The scanner checks public homepage/About/Contact pages.")
   
    confirm = input("\nStart scanning? (Y/N): ").strip().lower()
    if confirm != "y": return


    output_root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "Extracted_Contacts")
    os.makedirs(output_root, exist_ok=True)
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    output_folder = os.path.join(output_root, "contacts_" + timestamp)
    os.makedirs(output_folder, exist_ok=True)


    csv_path = os.path.join(output_folder, "business_contacts.csv")
    txt_path = os.path.join(output_folder, "contact_details.txt")
    emails_path = os.path.join(output_folder, "business_emails_only.txt")
    no_email_path = os.path.join(output_folder, "websites_without_role_email.txt")
    social_path = os.path.join(output_folder, "social_profile_links_found.txt")
    report_path = os.path.join(output_folder, "contact_extraction_report.txt")


    text_blocks = []
    all_emails = set()
    no_email_sites = []
    all_social_urls = set()
    failures = []


    with open(csv_path, "w", newline="", encoding="utf-8-sig") as file:
        csv.writer(file).writerow(["Website URL", "Generic Business Emails", "Public Phone Numbers", "Pages Checked", "Social Profile Links Found", "Scan Error"])


    for index, website in enumerate(websites, 1):
        print(f"\n[{index}/{len(websites)}] Scanning {website}")
        emails, phones, pages, socials, error = scan_one_business_website(website)
        all_emails.update(emails)
        all_social_urls.update(socials)
        if not emails: no_email_sites.append(website)
        if error: failures.append((website, error))


        row = [website, "; ".join(emails), "; ".join(phones), "; ".join(pages), "; ".join(socials), error or ""]
        with open(csv_path, "a", newline="", encoding="utf-8-sig") as file:
            csv.writer(file).writerow(row)


        block = ["WEBSITE: " + website, "EMAILS:"]
        block.extend(emails if emails else ["No generic business email found"])
        block.append("PHONE NUMBERS:")
        block.extend(phones if phones else ["No public phone number found"])
        block.append("PAGES CHECKED:")
        block.extend(pages if pages else ["No page successfully checked"])
        block.append("SOCIAL PROFILE LINKS (recorded only):")
        block.extend(socials if socials else ["None found on homepage"])
        if error: block.append("ERROR: " + error)
        text_blocks.append("\n".join(block) + "\n" + "-" * 65 + "\n")


        with open(txt_path, "w", encoding="utf-8") as file: file.write("\n".join(text_blocks))
        with open(emails_path, "w", encoding="utf-8") as file: file.write("\n".join(sorted(all_emails)))
        with open(no_email_path, "w", encoding="utf-8") as file: file.write("\n".join(no_email_sites))
        with open(social_path, "w", encoding="utf-8") as file: file.write("\n".join(sorted(all_social_urls)))


        print("Generic business emails:", len(emails))
        print("Public phone numbers:", len(phones))
        print("Pages checked:", len(pages))


    with open(report_path, "w", encoding="utf-8") as file:
        file.write("PUBLIC BUSINESS CONTACT EXTRACTION REPORT\n" + "=" * 48 + "\n")
        file.write(f"Websites in input: {len(websites)}\n")
        file.write(f"Websites with generic business emails: {len(websites) - len(no_email_sites)}\n")
        file.write(f"Websites without generic business emails: {len(no_email_sites)}\n")
        file.write(f"Unique generic business emails: {len(all_emails)}\n")
        file.write(f"Websites with scan errors: {len(failures)}\n")
        file.write("\nGenerated: " + datetime.now().strftime("%Y-%m-%d %H:%M:%S") + "\n")


    print("\nCONTACT SCAN COMPLETED")
    print("Websites scanned:", len(websites))
    print("Unique generic business emails:", len(all_emails))
    print("Output folder:", output_folder)




# =====================================================
# MAIN MENU
# =====================================================


def main():
    while True:
        print("\n" + "=" * 55)
        print("          SMART BACKLINK & CONTACT TOOL")
        print("             VERSION 4.0 (PROFESSIONAL)")
        print("=" * 55)
        print("1. Professional Backlink Extractor (Excel Output)")
        print("2. Public Business Contact Extractor")
        print("3. Exit")


        choice = input("\nChoose 1, 2 or 3: ").strip()


        if choice == "1": run_backlink_extractor()
        elif choice == "2": run_business_contact_extractor()
        elif choice == "3": print("Goodbye!"); break
        else: print("Invalid choice.")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("\n\nTool stopped by user.")
    except Exception as error:
        print("\nUnexpected error:", error)
    finally:
        SESSION.close()

