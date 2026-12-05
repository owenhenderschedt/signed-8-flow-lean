# Publishing version 0.1.0

## 1. Verify the source on macOS

From the project directory, run the following commands. Homebrew supplies Elan (the Lean toolchain manager) and the GitHub CLI. The build reads the pinned dependency revisions from the existing manifest.

```sh
brew install elan-init gh
lean --version
xargs lake exe cache get < scripts/mathlib-cache-roots.txt
./verify.sh
```

A successful check exits with status zero. The axiom report includes the declarations listed in [Verification.lean](Flow8/Verification.lean).

## 2. Create the GitHub repository

Run this block once from the extracted project, after checking the active account with `gh auth status`. It creates a public repository under that account. If you want an organization to own the repository, use its name as the owner instead.

```sh
gh auth status || gh auth login --hostname github.com --web
gh auth setup-git
(
  set -eu
  owner=$(gh api user --jq .login)
  git init -b main
  git add -- .
  git commit -m "Add Lean formalization of the signed 8-flow theorem"
  gh repo create "$owner/signed-8-flow-lean" --public --source=. --remote=origin --push \
    --description "Lean formalization of the nowhere-zero integer 8-flow theorem for finite flow-admissible signed graphs"
)
```

GitHub runs **Verify Flow8** on the initial push. Open the Actions tab to inspect the result. Record the green commit for the release. If a push was interrupted after repository creation, inspect `git remote -v` and `gh repo view` before retrying.

## 3. Archive the verified commit on Zenodo

1. Sign in to [Zenodo](https://zenodo.org/) and connect the GitHub account that administers the repository.
2. In [Zenodo's GitHub settings](https://zenodo.org/account/settings/github/), sync the repository list and enable **signed-8-flow-lean**. Do this before publishing the GitHub release.
3. From the checkout on the verified commit, publish the GitHub release with the block below. It checks for a passing push workflow for the exact local commit, then targets that commit.

```sh
(
  set -eu
  sha=$(git rev-parse HEAD)
  run=$(gh run list --workflow verify.yml --event push --commit "$sha" --limit 1 --json conclusion --jq '.[0].conclusion // ""')
  if [ "$run" != success ]; then
    echo "Check Verify Flow8 on GitHub for this commit before releasing."
    exit 1
  fi
  gh release create v0.1.0 --target "$sha" \
    --title "Signed 8-flow formalization v0.1.0" \
    --notes "Lean 4.35.0 formalization of the nowhere-zero integer 8-flow theorem. The source includes pinned dependencies, the manuscript-to-code proof map, and a transitive axiom check for the public theorem."
)
```

4. Open Zenodo's record for the release and check the title, version, authors (Henry Echeverría, Owen Henderschedt), and license. Copy the DOI assigned to **this version** into the manuscript's software citation. For a link that follows the project across releases, use the all-versions DOI shown on the record.
5. Once the DOI exists, add its link to the GitHub README on the main branch. Future software changes can be archived under a new version tag.

[Zenodo repository setup](https://help.zenodo.org/docs/github/enable-repository/) · [Zenodo software metadata](https://help.zenodo.org/docs/github/describe-software/) · [GitHub release command](https://cli.github.com/manual/gh_release_create)
