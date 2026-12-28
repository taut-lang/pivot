"""Upstream zupat/related_post_gen `python/related.py` (target-language benchmark input for Pivot vs CPython)."""

from collections import defaultdict
import json
import os
import time

TOPN = 5


def main():
    in_path = os.environ.get("RELATED_POSTS_IN", "../posts.json")
    out_path = os.environ.get("RELATED_POSTS_OUT", "../related_posts_python.json")

    with open(in_path, "rb") as f:
        posts = json.loads(f.read().decode("utf-8"))

    t0 = time.monotonic()

    tag_map = defaultdict(list)
    for idx, post in enumerate(posts):
        for tag in post["tags"]:
            tag_map[tag].append(idx)

    n = len(posts)
    all_related_posts = [None] * n

    for this_post_idx, post in enumerate(posts):
        tagged_post_count = [0] * n

        for tag in post["tags"]:
            for other_idx in tag_map[tag]:
                tagged_post_count[other_idx] += 1

        tagged_post_count[this_post_idx] = 0

        top5 = [0] * (TOPN * 2)
        min_tags = 0

        for j, count in enumerate(tagged_post_count):
            if count > min_tags:
                upper_bound = (TOPN - 2) * 2
                while upper_bound >= 0 and count > top5[upper_bound]:
                    top5[upper_bound + 2] = top5[upper_bound]
                    top5[upper_bound + 3] = top5[upper_bound + 1]
                    upper_bound -= 2
                insert_pos = upper_bound + 2
                top5[insert_pos] = count
                top5[insert_pos + 1] = j
                min_tags = top5[TOPN * 2 - 2]

        top_posts = [None] * TOPN
        for i in range(1, 10, 2):
            top_posts[i // 2] = posts[top5[i]]

        all_related_posts[this_post_idx] = {
            "_id": post["_id"],
            "tags": post["tags"],
            "related": top_posts,
        }

    t1 = time.monotonic()
    print(f"Processing time (w/o IO): {(t1 - t0) * 1000.0:.2f} ms")

    with open(out_path, "wb") as f:
        f.write(json.dumps(all_related_posts).encode("utf-8"))


if __name__ == "__main__":
    main()
