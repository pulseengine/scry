---
id: DOC-RELEASING
type: guide
title: "Releasing scry"
status: draft
tags: [release, ci]
---

# Releasing scry

Pushing a tag `vX.Y.Z` starts `release.yml`. It works in this order:

1. Look up the commit that the tag names. Every later job builds exactly this
   commit.
2. Build the component, the command-line tools and the MC/DC evidence, then run
   the built component through the test programs.
3. Sign everything and upload it as a **draft** release, which users can't see.
4. Check that the uploaded files and the signed list `SHA256SUMS.txt` match and
   that the tag still names the same commit. Only then publish it.
5. Publish the crates to crates.io, and the dashboard next to it. The crates job
   checks first that the release is public and that the tag names the same commit.

The workflow does not check that the tagged commit is on main or that CI passed
for it. Check both before you push the tag.

A version on crates.io can't be replaced, so it comes after the release.

## If something fails

| what failed | what users see | what to do |
|---|---|---|
| anything before the release is published | nothing | Run the whole workflow again for the same tag ("Re-run all jobs", or start it by hand). It replaces the draft. "Re-run failed jobs" is enough if the tag has not moved. |
| the last step of the release job, although the release is public | the release without crates and dashboard | Start "Publish to crates.io" by hand with the same tag. The dashboard can't be repeated for this version. |
| crates.io, before or between crates | the release, but crates are missing | Run only the failed job again. It skips crates that are already online. Or start "Publish to crates.io" by hand with the same tag. |
| the dashboard | the release and the crates | Run only the failed job again. |

GitHub can take a moment to show a new release. The crates job asks for it five
times, about 15 seconds apart. If it still fails with "is not-published", run only
the failed job again; don't start the whole workflow.

`release.yml` stops if the version is already public, so it never changes a
published release. To repair one, make a new version.

## Trying it without a release

`publish-dry-run.yml` runs the publishing job on pull requests that change it. It
prepares and compiles all crates and uploads nothing. On your own machine:

```sh
rustc --edition 2024 scripts/publish.rs -o publish && ./publish dry-run
```

The dry run does not cover the token, the upload itself, the draft release, or
the checks of the tag and the release.
