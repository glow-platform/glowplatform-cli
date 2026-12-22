# glow

`glow` is the command line for Apps on Glow Platform. From your terminal you can see how your App is doing, read its logs, ship a release or roll one back, change its settings and secrets, open a database shell and run one-off commands.

It talks to the Platform's API and nothing else. It holds no cloud credential of any kind, only your own Platform session (or a `GLOW_TOKEN`), and every call it makes goes in the Platform's audit log.

> **Heads up:** developer access to Glow Platform is an invite-only preview. You can install `glow` today, but signing in only works once we've invited you.

## Install

```sh
npm i -g @glowplatform/cli
glow --version
```

You can also run it without installing, with `npx @glowplatform/cli help`. Please don't type `npx glow`: that name belongs to an unrelated package on npm, and it isn't us.

`glow` needs Node.js 22.15 or later. It's one file with no dependencies, and it uses Node's built-in `fetch` and `WebSocket`.

## Sign in

```sh
glow login
```

`glow login` uses GitHub's device flow. It prints a one-time code and a github.com address; you enter the code there, approve the Glow Platform app, and you're in. Your session stays alive for 30 days past each time you use it, up to 90 days from when you signed in, and then you run `glow login` again. `glow logout` ends it right away.

We save the session in `credentials.json` in glow's config folder, readable only by you (mode 0600). That folder is the first of:

- `$GLOW_CONFIG_DIR`, if you set it to an absolute path
- `%APPDATA%\glow` on Windows
- `$XDG_CONFIG_HOME/glow`, if that's set
- `~/.config/glow`

`glow whoami` shows who you're signed in as and your role on each App. Your role comes from GitHub: write access to an App's repository makes you a developer on it, and maintain or admin access makes you a maintainer. `glow sessions` lists your sessions on every machine, and `glow sessions revoke <session id>` ends one you no longer trust, such as one on a lost laptop.

## Create an App

Once we've invited you, you'll get a code from us. Accept it, then create your App:

```sh
glow invite accept <code>           # once, signed in as the GitHub account the invitation names; asks you to agree to the terms of service
glow app create "My App"            # your App and its Dev App; run it again to pick up where it stopped
```

Accepting is agreeing to the Glow Platform terms of service: `glow invite accept` shows their link and asks in a terminal; elsewhere add `--agree-terms` once you have read them.

`glow app create` takes you through each step and opens each page for you (`--print` only prints them): linking your Shopify Partner organization, adding a card on Stripe's page, and an empty repository with the Glow Platform GitHub app installed (`glow app link <owner/repo>` does that step on its own). `--plan starter|standard|business` picks the plan, and `--client <client>` picks the Client if you create Apps for more than one.

## A tour

`glow help` lists every command, and `glow help <command>` (or `<command> --help`) shows one. Most commands take an App id as `[app]`. Leave it out and `glow` uses `--app`, then `GLOW_APP`, then your only App if you have just one. Every command takes `--json` if you'd rather have the raw answer.

**See what's going on**

```sh
glow apps                           # the Apps you can act on, and what each is for; --search finds one
glow app note my-app                # what the App is for; add "<text>" to write it
glow status my-app                  # what's serving, the pin, the kill switch, recent releases
glow logs my-app --since 1h         # recent log lines; also --severity, --source, --grep, --limit
glow logs my-app --source build     # the newest release's build log, or another's with --commit
glow open my-app                    # open the App in a browser
```

**Ship it**

```sh
glow deploy my-app --wait           # release the branch head now, through every gate a push goes through
glow deploy my-app --retry          # run its failed release again, when the cause was not the code
glow releases my-app                # recent releases and config releases
glow rollback my-app                # pin an earlier release and move all traffic to it
glow lock my-app --reason "<text>"  # hold the App's releases; what serves now stays
glow unlock my-app                  # lift the lock or the pin, so the newest waiting release carries on
glow previews my-app                # your pull-request previews
glow previews open my-app <pr>      # open one, signed in with your GitHub access
glow previews share my-app <pr>     # a 24-hour link for a reviewer without a sign-in
```

`glow rollback --to <sha or revision>` picks the release, and `--shopify` also releases the Shopify app version that was live then. A rollback never changes the database: it lists the migrations that stay, and asks first when one of them removed data. Without a terminal it stops and prints the command that confirms. A coding agent should put that question to a person.

**Configure it**

```sh
glow env set my-app NAME=value --wait
glow env unset my-app NAME
glow secrets set my-app NAME        # the value comes from stdin, --from-file <path>, or a hidden prompt
glow env status my-app <config release id>
```

Each of these is a gated release of the serving image, and changing them needs the maintainer role. A secret's value is never taken from the command line, and `glow` never prints it back.

**Look at the data, run a command**

```sh
glow db shell my-app                # a 60-minute Postgres login through psql, read-only unless --rw
glow run my-app --wait -- node scripts/backfill.js
glow run status my-app <run id>
```

`glow db shell --print` shows the connection details instead of starting psql. Note that a `glow run` command and its arguments aren't secret: they're kept with the run.

**Billing**

```sh
glow billing status my-app          # your plan, events and busy hours used, the overage cap and what happens at it
glow billing card                   # add your Client's card, on Stripe's page (we never see it)
glow billing portal                 # Stripe's portal: change the card, see your invoices
```

**Moving an App from Gadget**

```sh
glow migrate status my-app          # every step of the move: done, waiting on whom, or not started, and what is next
glow migrate key set my-app --gadget-app <slug>
glow migrate run my-dev-app count  # then export, compare and handover, run by the Platform
glow migrate rehearse my-app       # the whole rehearsal on the Dev App, from your App's checkout
glow migrate settings my-app        # every setting the App reads, where its value comes from, and which your Apps lack
glow migrate settings enter my-app  # type the missing ones at hidden prompts: one release for each App
```

The move reads your App's records from Gadget with a system-admin API key. This prints the steps to make one in Gadget's editor, then reads the key at a hidden prompt, tests it and stores it. It needs the maintainer role, and `--env <slug>` picks a Gadget environment other than production. `glow migrate key show my-app` lists the keys you have stored, with what each can do and when it was stored, never the key itself. `glow migrate run` then runs each Gadget step on the Dev App as a job under your App's own identities, with that key for the one run and nothing left behind afterwards: count before export, then compare and the token handover. It exits 0 complete, 4 incomplete and worth running again, 3 refused, 1 failed and 6 when it waits on someone, and names who and the one command. `glow migrate runs my-dev-app` lists the runs. `glow migrate rehearse my-app` does the whole rehearsal in one command: it checks your types snapshot, counts, exports until a second pass changes nothing, compares with your cases file and hands over a dev store's token, stops only for the Install click and a protected customer data request (run it again to carry on), and records the result the cutover needs. Production runs are a Platform operator's, and so is the cutover sitting, which we hold with you: it checks everything and shows each step and the undo first, and the switch starts only when the Platform's owner gives the go at a terminal. A coding agent reads `glow migrate status my-app --json` before it acts on the move.

`glow migrate settings` handles names only. You type each value at a hidden prompt, never on the command line, and a coding agent never sees one. `glow migrate settings check my-app --for cutover` exits 0 when the production App has them all.

**Coding agents**

`glow mcp` is an MCP server on stdio with read tools (status, logs, releases, previews, run status, env status, billing status, agent release status). Point your coding agent's MCP config at the command `glow mcp`.

To give the agent less than you have, make it its own token and put it in the MCP config's `env` as `GLOW_TOKEN`: `glow tokens create my-app --name my-agent --agent` reads and changes nothing, and `--grant rollback` lets it roll back too. `--grant deploy` releases to production only on an App whose agent release latch a maintainer turned on with `glow agent-release on`. With an agent token so granted, `glow mcp` also offers `rollback`, and `deploy` and `unpin`; a person's session never gets them. Every call it makes is audited under that token.

`glow` exits 0 when it's done, 1 when the Platform refused or something failed, and 2 for a usage error (in which case nothing was sent).

## CI: use a GLOW_TOKEN

Your CI shouldn't use your session. Make it a token instead:

```sh
glow tokens create my-app --name ci --role developer --days 90
```

That prints a `glowt_…` token once, on stdout by itself, for one App, with a role no higher than yours. Store it in your CI's secret store as `GLOW_TOKEN`. When `GLOW_TOKEN` is set, it wins over any session stored on the machine:

```sh
GLOW_TOKEN=… glow deploy my-app --wait
```

`glow tokens` lists your tokens (never the token itself) and `glow tokens revoke <token id>` ends one right away. A token outlives the session that made it, so `glow logout` leaves your CI working, while `glow sessions revoke` ends the session's tokens too.

## Help and support

Issues aren't open on this repository yet. If something's broken or confusing, tell us through Glow support and we'll take it from there.

## License

MIT. See [LICENSE](LICENSE).
