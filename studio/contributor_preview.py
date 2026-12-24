"""Public, read-only contributor discovery. Never accepts addresses or credentials."""
from __future__ import annotations

import json
from pathlib import Path

LEDGER = Path(__file__).resolve().parents[1] / "bounties" / "ledger.json"
BOARD = "https://bounty.crust.trade"
MCP = "https://crust.trade/mcp"


def catalog() -> dict:
    try:
        ledger = json.loads(LEDGER.read_text(encoding="utf-8"))
        if ledger.get("schema") != "crust-bounty-ledger/v1":
            raise ValueError("Unexpected ledger schema")
        rows = ledger["slots"]
        if not isinstance(rows, list) or len(rows) > 1000:
            raise ValueError("Invalid ledger")
        slots = [
            {key: row[key] for key in ("slot_id", "title", "status", "reward_sol", "deadline", "issue_url")}
            for row in rows if row["status"] == "open"
        ]
    except (OSError, ValueError, KeyError, TypeError):
        return {"status": "unavailable", "board": BOARD, "note": "Check the board directly."}
    return {"status": "snapshot", "updated_at": ledger.get("updated_at"),
            "synced_at": ledger.get("synced_at"), "open_slots": slots,
            "board": BOARD, "note": "Bundled snapshot; check the live issue and obtain explicit maintainer activation before work. No slot is reserved or payout promised by this tool."}


def onboarding() -> dict:
    return {
        "mcp": MCP,
        "skill": "https://crust.trade/SKILL.md",
        "source": "https://github.com/Solizardking/Crust",
        "board": BOARD,
        "wallet_standard": "https://openwallet.sh/",
        "wallet_documentation": "https://docs.openwallet.sh/",
        "wallet_setup": "Optional, performed by the human contributor in their own trusted local wallet environment. A public Solana receiving address is enough for payout coordination after acceptance.",
        "claim": BOARD + "/claim",
        "review_required": True,
        "note": "Never send seed phrases, private keys, wallet credentials or payout addresses to this MCP. No wallets are created or accessed here; no actions, signing, or payments are performed. Use the official private claim flow after maintainer acceptance."
    }
