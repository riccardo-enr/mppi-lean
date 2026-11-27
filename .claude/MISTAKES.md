# Mistakes

## 2026-11-27 - mppi-lean - told user a new shell would have lake on PATH

- What went wrong: after the elan install I said "open a new shell" would make `lake` available. The user's terminal still had no `lake`.
- Root cause: the elan installer only writes PATH to `~/.zprofile` (login shells). `~/.zshrc` (a symlink to `~/.dotfiles/zsh/.zshrc`) had no elan line, so non-login terminals never saw it.
- Rule: after any installer that edits shell profiles, check which file it wrote to (`grep -n <tool> ~/.zshrc ~/.zprofile ~/.profile`) and verify with `zsh -ic 'command -v <tool>'` before telling the user the tool is ready.

## 2026-11-27 - mppi-lean - told user `<Space>i` opens the Lean infoview

- What went wrong: I wrote `<Space>i` (lean.nvim's `<LocalLeader>i`) into the tutorial; in the user's Neovim `<Space>i` is the codex prefix.
- Root cause: I checked only that maplocalleader is Space, not whether Space+key was already taken (leader and localleader are both Space).
- Rule: before naming a keybinding to the user, check it for conflicts (`rg '<leader>X'` in the config, or `maparg` in a headless nvim on a file of the right filetype).

## 2026-11-27 - mppi-lean - edited lakefile.toml instead of using lakefile.lean

- What went wrong: I added the Tutorial lib to `lakefile.toml`; the user's setup does not support the TOML lakefile.
- Root cause: I kept the format `lake new` generated without checking which lakefile format the user's tooling expects.
- Rule: in Lean projects, use `lakefile.lean` (Lean DSL), never `lakefile.toml`.

## 2026-11-27 - mppi-lean - looked for a Beamer .tex deck instead of the LeanTeX nvim plugin

- What went wrong: asked to "build the slides", I searched for .tex decks and started a hand-written Beamer deck; the user meant leantex.nvim (`:LeanTexBuild`), which builds LeanTeX slides written in Lean.
- Root cause: I did not connect the earlier "needs lakefile.lean" request to the user's nvim tooling, and did not check ~/.config/nvim for a slides plugin first.
- Rule: when the user names a workflow (slides, build, view) in a project, grep ~/.config/nvim/lua/plugins for a matching plugin before picking a toolchain.
