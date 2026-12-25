#!/usr/bin/env bash
# release-state.sh published|not-published <tag>
# Fails unless the GitHub release for <tag> is in the expected state. A draft is
# not published. An answer that is neither yes nor no (network, rights) fails.
# "published" is asked up to five times, 15 seconds apart, because GitHub can
# answer late right after publishing. "not-published" is asked once.
set -euo pipefail
WANT="$1"; TAG="$2"
case "$WANT" in
  published) TRIES=5 ;;
  not-published) TRIES=1 ;;
  *) echo "::error::unknown state '$WANT'"; exit 2 ;;
esac
for ((n = 1; n <= TRIES; n++)); do
  if ((n > 1)); then sleep "${RELEASE_STATE_PAUSE:-15}"; fi
  CODE=$(gh api -i "repos/$GITHUB_REPOSITORY/releases/tags/$TAG" 2>/dev/null | awk 'NR==1{print $2}') || true
  case "$CODE" in
    200) IS=published ;;
    404) IS=not-published ;;
    *) IS="unknown (answer: ${CODE:-none})" ;;
  esac
  if [ "$IS" = "$WANT" ]; then echo "release $TAG is $IS"; exit 0; fi
  echo "question $n of $TRIES: release $TAG is $IS, expected $WANT"
done
echo "::error::release $TAG is $IS, expected $WANT"
exit 1
