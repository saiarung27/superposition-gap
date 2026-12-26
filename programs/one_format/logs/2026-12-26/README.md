# Logs of the experiments for Theorems L, M and N, 26 December 2026 (UTC)

Every log has the command, the time, the commit, the versions, the raw output and the exit code. All runs ended with exit code 0.

- `sizes_*`, `programs_*`, `training_before`, `training_traced`, `training_after`, `gpt2_errors`: programs as in commit 1123a34.
- `training_causes`, `training_free`, `sizes_three_active`: run later. They name commit 6cd0d83, a local commit that was replaced before the push in order to remove local folder names from the Lean logs. Its programs are the same as in the commit that added these logs.
- `gpt2_errors` used `model.safetensors` of `openai-community/gpt2` from Hugging Face, SHA-256 248dfc3911869ec493c76e65bf2fcf7f615828b0254c12b473182f0f81d3a707. The file is not in this repository.
- The exploratory runs before these logs are not kept, and no claim rests on them. The table of sizes was found by `bisect.sh`; only the final sizes are in the logs.
