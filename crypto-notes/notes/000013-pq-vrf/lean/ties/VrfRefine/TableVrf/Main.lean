import VrfRefine.TableVrf.Statement
import VrfRefine.TableVrf.Proof.LotteryGames
import VrfRefine.TableVrf.Proof.Derived
import Vrf.Hash.Lottery.Main
namespace VrfRefine.TableVrf.Main
theorem slots : Slots := TableVrf.slots
theorem table_verifies : Table.Judges ∧ Table.Verifies ∧ Table.Parsers := ⟨Table.judges, Table.verifies, Table.parsers⟩
theorem table_owns : Table.Owns := Table.owns
theorem table_plays : Table.Plays := Table.plays
theorem table_secret : Table.Secret := Table.secret_of Vrf.Hash.Secrecy.merkle
theorem chain_verifies : Chain.Places ∧ Chain.Judges ∧ Chain.Verifies ∧ Chain.Parsers :=
  ⟨Chain.places, Chain.judges, Chain.verifies, Chain.parsers⟩
theorem chain_owns : Chain.Owns := Chain.owns
theorem chain_plays : Chain.Plays := Chain.plays
theorem chain_secret : Chain.Secret := Chain.secret_of Vrf.Hash.Secrecy.chain
theorem lottery_terms : Lottery.Registers ∧ Lottery.Reads ∧ Lottery.Gaps := ⟨Lottery.registers, Lottery.reads, Lottery.gaps⟩
theorem lottery_verifies : Lottery.Verifies ∧ Lottery.VerifiesAny ∧ Lottery.Parsers :=
  ⟨Lottery.verifies, Lottery.verifiesAny, Lottery.parsers⟩
theorem lottery_owns : Lottery.Owns := Lottery.owns
theorem lottery_runs : Lottery.Runs := Lottery.runs_of Lottery.owns Lottery.verifies Lottery.reads
theorem lottery_plays : Lottery.Plays := Lottery.plays_of lottery_runs
theorem lottery_safe : Lottery.Safe := Lottery.safe_of lottery_plays
theorem lottery_fair : Lottery.Fair := Lottery.fair_of lottery_plays Vrf.Hash.Lottery.games.2.2
theorem lottery_secret : Lottery.Secret := Lottery.secret_of lottery_plays Vrf.Hash.Lottery.secrecy.2.1
theorem table_page : Table.Page := Table.page_of Vrf.Hash.Bias.main.2.2.2.2 Vrf.Hash.Secrecy.page
theorem chain_page : Chain.Page := Chain.page_of Vrf.Hash.Bias.main.2.2.2.1 Vrf.Hash.Secrecy.page
theorem derived : Equalities ∧ Clones := ⟨equalities, clones⟩
end VrfRefine.TableVrf.Main
