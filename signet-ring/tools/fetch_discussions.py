#!/usr/bin/env python3
"""johnny-shaman/Sign の Discussions を、本文・コメント・返信ごと JSON に書き出す。

使い方(GitHub に `gh auth login` 済みの PC で):
    python3 tools/fetch_discussions.py > docs/discussions.json
    python3 tools/fetch_discussions.py --since 2026-11-01      (その日以後に活動のあった物だけ)
要るもの: gh(GitHub CLI)。Discussions の API は GraphQL だけなので、gh api graphql を呼ぶ。
"""
import json, subprocess, sys

OWNER, REPO = "johnny-shaman", "Sign"

def gql(query, **vars):
    args = ["gh", "api", "graphql", "-f", "query=" + query]
    for k, v in vars.items():
        if v is not None: args += ["-F" if isinstance(v, int) else "-f", "%s=%s" % (k, v)]
    out = subprocess.run(args, capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit("gh api graphql が失敗しました: " + out.stderr.strip())
    return json.loads(out.stdout)["data"]

LIST = """query($owner:String!,$repo:String!,$after:String){repository(owner:$owner,name:$repo){
  discussions(first:50,after:$after,orderBy:{field:UPDATED_AT,direction:DESC}){pageInfo{hasNextPage endCursor}
    nodes{number title createdAt updatedAt url author{login} category{name} body}}}}"""

COMMENTS = """query($owner:String!,$repo:String!,$num:Int!,$after:String){repository(owner:$owner,name:$repo){
  discussion(number:$num){comments(first:50,after:$after){pageInfo{hasNextPage endCursor}
    nodes{author{login} createdAt updatedAt body replies(first:100){nodes{author{login} createdAt updatedAt body}}}}}}}"""

def main():
    since = None
    if "--since" in sys.argv: since = sys.argv[sys.argv.index("--since") + 1]
    ds, after = [], None
    while True:
        r = gql(LIST, owner=OWNER, repo=REPO, after=after)["repository"]["discussions"]
        for d in r["nodes"]:
            if since and d["updatedAt"] < since: continue
            cs, ca = [], None
            while True:
                c = gql(COMMENTS, owner=OWNER, repo=REPO, num=d["number"], after=ca)["repository"]["discussion"]["comments"]
                cs += c["nodes"]
                if not c["pageInfo"]["hasNextPage"]: break
                ca = c["pageInfo"]["endCursor"]
            d["comments"] = cs
            ds.append(d)
        if not r["pageInfo"]["hasNextPage"]: break
        after = r["pageInfo"]["endCursor"]
    json.dump(ds, sys.stdout, ensure_ascii=False, indent=1)

if __name__ == "__main__":
    main()
