import OneWayActions.Votes.AlmostSurely
import OneWayActions.Machines.Calculus
import OneWayActions.Background.Codes

/-!
# An oracle on strings

A machine cannot write down the program of a vote. So, as in the paper, a query names what it wants, through a map that is
fixed before the table is drawn. Where the paper lists the kinds of query, here a string names a *service* and a request, and
the oracle runs that service's algorithm on the voting oracle. The algorithm may cost no more than the length of the string,
so a small circuit gains nothing by this.

A *world* is a list of services with a table. Every property that we want will hold in *almost all worlds*: for every list
that includes certain services, and then for almost every table. Any finitely many such properties hold together in some
world, and that is how one oracle comes to serve for all parts of Theorem 1.1.
-/

noncomputable section
namespace OneWayActions.Hashing
open Complexity Cryptography Classical Filter

variable (H : Hashing)

/-- A service has an algorithm for each request. It may refer to the algorithms behind shorter strings, as Eve has to. -/
abbrev Service : Type := (List Bool → H.Alg Bool) → List Bool → H.Alg Bool

variable {H} in
/-- The algorithm behind the string `x`, which consists of the number of a service, a request, and padding. -/
def behind (services : List H.Service) (x : List Bool) : H.Alg Bool :=
  let name := (ofPrefix (ℕ × List Bool) x).getD (0, [])
  let shorter (y : List Bool) := if _ : y.length < x.length then behind services y else .ret false
  (services.getD name.1 (fun _ _ => .ret false) shorter name.2).cutOff Query.size false x.length
termination_by x.length

variable {H} in
/-- The oracle on strings, with these services and the table `F`. -/
def onStrings (services : List H.Service) (F : Table H.Query) : Oracle := fun x => (behind services x).run (oracle F)

/-- All the choices that make up the oracle. -/
structure World where
  services : List H.Service
  table : Table H.Query
  proper : table.Proper

/-- **Almost all worlds.** -/
def worlds : Filter H.World where
  sets := {S | ∃ needed : List H.Service, ∀ services, needed ⊆ services →
    ∀ᶠ F in almostSurely H.Query, ∀ proper, ⟨services, F, proper⟩ ∈ S}
  univ_sets := ⟨[], fun _ _ => .of_forall fun _ _ => trivial⟩
  sets_of_superset := fun ⟨needed, h⟩ sub =>
    ⟨needed, fun services has => (h services has).mono fun _ h proper => sub (h proper)⟩
  inter_sets := fun ⟨needed, h⟩ ⟨needed', h'⟩ => ⟨needed ++ needed', fun services has =>
    ((h services (List.append_subset.1 has).1).and (h' services (List.append_subset.1 has).2)).mono
      fun _ h proper => ⟨h.1 proper, h.2 proper⟩⟩

/-- What holds in almost all worlds holds in some world. -/
instance : H.worlds.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨needed, h⟩ =>
  let ⟨_, proper, mem⟩ := (eventually_proper.and (h needed (List.Subset.refl _))).exists
  ⟨_, mem proper⟩

variable {H} {α : Type} [Coded α] {Y : α → Type} [∀ a, Coded (Y a)]

/-- What holds for almost every table, whatever the services, holds in almost all worlds. -/
theorem eventually_worlds {p : List H.Service → Table H.Query → Prop}
    (h : ∀ services, ∀ᶠ F in almostSurely H.Query, p services F) : ∀ᶠ w in H.worlds, p w.services w.table :=
  ⟨[], fun services _ => (h services).mono fun _ holds _ => holds⟩

/-- **The oracle of a world.** -/
protected def World.oracle (w : H.World) : Oracle := onStrings w.services w.table

/-! ## What a machine can get from the oracle -/

theorem costsAtMost_behind (services : List H.Service) (x : List Bool) :
    (behind services x).CostsAtMost Query.size x.length := by
  rw [behind]
  exact QueryAlg.costsAtMost_cutOff _ _ _ _

/-- One padded query runs an algorithm of polynomial cost. The algorithm may refer to the strings within its budget. -/
theorem eventually_serves (alg : (List Bool → H.Alg Bool) → α → H.Alg Bool) {budget : α → ℕ} (poly : PTime enc budget)
    (cheap : ∀ f a, (alg f a).CostsAtMost Query.size (budget a))
    (shorter : ∀ f g a, (∀ y : List Bool, y.length < budget a → f y = g y) → alg f a = alg g a) :
    ∀ᶠ w in H.worlds, OTime enc (fun a => (alg (behind w.services) a).run (oracle w.table)) fun _ => w.oracle := by
  let service : H.Service := fun f request => (ofPrefix α request).elim (.ret false) (alg f)
  refine ⟨[service], fun services has => .of_forall fun F proper => ?_⟩
  obtain ⟨i, named⟩ := List.getElem?_of_mem (has List.mem_cons_self)
  -- The query is the number `i` of the service, the request `a`, and padding that pays for the algorithm.
  refine OTime.congr (OTime.ask (O := fun _ => World.oracle ⟨services, F, proper⟩)
    (q := fun a : α => encode (i, encode a) ++ List.replicate (budget a) false) (by ptime)) fun a => ?_
  simp only [World.oracle, onStrings]
  rw [behind]
  simp only [ofPrefix_append, Option.getD_some, List.getD_eq_getElem?_getD, named, service, ofPrefix_encode, Option.elim,
    List.length_append, List.length_replicate]
  rw [(QueryAlg.cutOff_of_le _ (((cheap _ a).sum_le _).trans (Nat.le_add_left _ _))).1]
  exact congrArg _ (shorter _ _ a fun y short => by rw [dite_eq_left (by omega)])

/-- A machine that can find each bit of the code of a short value can find the value. -/
theorem computes_of_bits {O : Oracle} {f : ∀ a, Y a} (short : Bounded enc Y)
    (bit : OTime enc (fun p : Σ _ : α, ℕ => (encode (f p.1)).getD p.2 false) fun _ => O) : O.Computes f := by
  obtain ⟨bound, bounded, fits⟩ := short
  obtain ⟨length, computed, le⟩ := bounded.exists_ptime
  have bits : OTime enc (fun a => (List.range (length a)).map ((encode (f a)).getD · false)) fun _ => O :=
    OTime.map (by ptime) bit
  -- These bits are the code followed by zeros, and a code shows where it ends.
  refine Oracle.computes_iff.2 <| OTime.congr (β := fun _ => Tree) (f' := fun a => enc (f a))
    (bits.apply fun _ l => (ofPrefix Tree l).getD .nil) fun a => ?_
  rw [map_getD_range (((codeLength_eq _).trans_le (fits a _)).trans (le a))]
  exact (congrArg (Option.getD · .nil) (ofPrefix_append (enc (f a)) _)).symm

/-- **The oracle computes whatever a few small queries can,** in almost all worlds. -/
theorem eventually_computes (alg : ∀ a, H.Alg (Y a)) {budget : α → ℕ} (poly : PTime enc budget)
    (cheap : ∀ a, (alg a).CostsAtMost Query.size (budget a)) (short : Bounded enc Y) :
    ∀ᶠ w in H.worlds, w.oracle.Computes fun a => (alg a).run (oracle w.table) := by
  filter_upwards [eventually_serves (α := Σ _ : α, ℕ) (fun _ p => (alg p.1).map fun y => (encode y).getD p.2 false)
    (poly.pull Sigma.fst PTime.self.sigmaFst) (fun _ p => (cheap p.1).map _) fun _ _ _ _ => rfl] with w bit
  exact computes_of_bits short (bit.congr fun _ => by simp)

/-- In particular it computes any function with short values that is fixed in advance. -/
theorem eventually_computes_fixed (f : ∀ a, Y a) (short : Bounded enc Y) : ∀ᶠ w in H.worlds, w.oracle.Computes f :=
  eventually_computes (fun a => .ret (f a)) (.const 0) (fun _ => trivial) short

end OneWayActions.Hashing
