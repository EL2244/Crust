import Vrf.Hash.Bias.Main
import Vrf.Hash.Walk.Proof.Unique
/-! The secret walk opens an input along paths of hashes. Its index points are the digests. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Quantum Quantum.Textbook Vrf.Core Vrf.Hash.Bias
variable {X Msg Pk : Type} {k h : ℕ} (s : Shape)

theorem addr_inj {j j' : Fin s.k} {i i' : s.Idx} (e : addr s j i = addr s j' i') : j = j' ∧ i = i' :=
  Prod.mk.inj (addr_pair s (c := (j, i)) (c' := (j', i')) e)
theorem of_mem_each {P α : Type} {n : ℕ} (f : Fin n → Log P α) {x : P} (h : x ∈ (each n f).2) : ∃ i, x ∈ (f i).2 := by
  induction n with
  | zero => cases h
  | succ n ih =>
    have : x ∈ (f 0).2 ++ ((each n fun i => f i.succ).2 ++ []) := h
    rw [List.append_nil, List.mem_append] at this
    exact this.elim (⟨0, ·⟩) fun h => (ih _ h).elim fun i h => ⟨_, h⟩
def inside : Point k Pk Msg → Node → Prop
  | .parent l r, y => y = l ∨ y = r
  | .roots r, y => ∃ j, y = r j
  | _, _ => False
def plain : Point k Pk Msg → Prop | .index .. | .output .. => False | _ => True
/-- y, as the hash of p, is a node of the key. -/
def atKey (p : Point s.k Pk Msg) (y : Node) : (κ : Kind) → Top s.k s.h κ → Prop
  | .tree, T => y = show Node from T
  | .flat, T => ∃ t j i x, p = .leaf t (addr s j i) x ∧ y = T j i
theorem atKey_one {p : Point s.k Pk Msg} {y y' κ T} (a : atKey s p y κ T) (b : atKey s p y' κ T) : y = y' := by
  cases κ
  · exact a.trans b.symm
  · obtain ⟨_, _, _, _, rfl, rfl⟩ := a
    obtain ⟨_, _, _, _, e, rfl⟩ := b
    injection e with _ e
    obtain ⟨rfl, rfl⟩ := addr_inj s e; rfl
def opens {M : Type → Type _} [Monad M] (H : Point s.k (Key s) Msg → M Node) (pk : Key s) (m : Msg) (π : Proof s) : M Bool :=
  if ∀ j, (π j).2.length = depth s.h s.kind then each s.k (reach s H pk m π) >>= (fits H · s.kind pk.2) else pure false
theorem verify_opens {M : Type → Type _} [Monad M] [LawfulMonad M] (H : Point s.k (Key s) Msg → M Node) (pk m π) :
    verify s H pk m π = opens s H pk m π >>= fun b => if b then some <$> H (.output pk m (π · |>.1)) else pure none := by
  unfold verify opens; split <;> simp

section
variable (g : Point s.k (Key s) Msg → Node) (pk : Key s) (m : Msg) (π : Proof s)
def branch (j : Fin s.k) : Log (Point s.k (Key s) Msg) Node :=
  let i := (reachI s g pk m π j).1
  noted g (.leaf pk.1 (addr s j i) (π j).1) >>= fun y => climb (par (noted g)) 0 i y (π j).2
theorem reach_log (j) : (reach s (noted g) pk m π j).2 =
    .index pk j m (if s.hides then before (π · |>.1) j else 0) :: (branch s g pk m π j).2 := by
  simp only [reach, index, Log.bind_snd, Log.map_snd]; rfl
theorem branch_fst (j) : (branch s g pk m π j).1 = (reachI s g pk m π j).2 := congrArg Prod.snd (reach_noted s g pk m π j)
theorem leads_branch (j) : Leads g plain inside (branch s g pk m π j) :=
  have := leads_climb (g := g) (ok := plain) (holds := inside) (pt := fun _ _ => Point.parent)
    (fun _ _ _ _ => ⟨trivial, Or.inl rfl, Or.inr rfl⟩)
  (Leads.noted (x := Point.leaf ..) trivial).bind (this ..).1 (this ..).2
theorem opens_log (h : (opens s (noted g) pk m π).1 = true) : (∀ j, (π j).2.length = depth s.h s.kind) ∧
    fits (M := Id) g (reachI s g pk m π) s.kind pk.2 = true ∧ ∀ x, x ∈ (opens s (noted g) pk m π).2 ↔
      (∃ j, x ∈ (reach s (noted g) pk m π j).2) ∨ x ∈ (fits (noted g) (reachI s g pk m π) s.kind pk.2).2 := by
  have e : (each s.k (reach s (noted g) pk m π)).1 = reachI s g pk m π :=
    ((Sim.value _).each fun j => reach_noted s g pk m π j).trans (each_id _)
  unfold opens at h ⊢; split at h
  · next l =>
    rw [Log.bind_fst, e] at h
    refine ⟨l, (sim_fits s (Sim.value _) (H := noted g) (fun _ => rfl) ..).symm.trans h, fun x => ?_⟩
    rw [if_pos l, Log.bind_snd, e, List.mem_append]
    exact or_congr_left ⟨of_mem_each _, fun ⟨j, h⟩ => mem_each _ j h⟩
  · cases h
end
theorem fits_log {g : Point s.k Pk Msg → Node} {κ} {T : Top s.k s.h κ} {r} (f : fits (M := Id) g r κ T = true) :
    (∀ x ∈ (fits (noted g) r κ T).2, plain x ∧ atKey s x (g x) κ T) ∧ ∀ j,
      (∃ x ∈ (fits (noted g) r κ T).2, inside x (r j).2) ∨ depth s.h κ = 0 ∧ ∀ t x, atKey s (.leaf t (addr s j (r j).1) x : Point s.k Pk Msg) (r j).2 κ T := by
  cases κ
  · exact ⟨fun x hx => by
      obtain rfl : x = .roots fun j => (r j).2 := by simpa [fits] using hx
      exact ⟨trivial, (of_decide_eq_true (p := g _ = show Node from T) f :)⟩, fun j => .inl ⟨.roots fun j => (r j).2, by simp [fits], j, rfl⟩⟩
  · exact ⟨fun x hx => (nomatch hx), fun j => .inr ⟨rfl, fun t x => ⟨t, j, _, x, rfl, (of_decide_eq_true f j).symm⟩⟩⟩

variable (e : Point s.k (Key s) Msg ↪ X)
@[reducible] def paths : Paths X Node (Key s) Msg where
  Dg := (j : Fin s.k) × (Fin j → Half)
  Sec := Fin s.k → Half
  Pf := Fin s.k → List Node
  keyed := ⟨fun u => e (u.2.elim (fun d => .index u.1.1 d.1 u.1.2 d.2) (.output u.1.1 u.1.2)), by
    rintro ⟨⟨_, _⟩, ⟨_, _⟩ | _⟩ ⟨⟨_, _⟩, ⟨_, _⟩ | _⟩ h <;> cases e.injective h <;> rfl⟩
  opens a x p := opens s (oracle e) a.1 a.2 fun j => (x j, p j)
  feeds x y := Sum.elim (fun x' => ∃ p, x' = e p ∧ inside p y) fun pk => ∃ p, x = e p ∧ atKey s p y s.kind pk.2
theorem run_opens (H : X → Node) (pk m π) : run H (opens s (oracle e) pk m π) =
    some ((opens s (noted (H ∘ e)) pk m π).1, (opens s (noted (H ∘ e)) pk m π).2.map e) := by
  have k (x) : (Bias.logged e H).rel (oracle e x) (noted (H ∘ e) x) := rfl
  exact (Bias.logged e H).ite (Sim.bind _ (Sim.each _ fun _ => sim_reach s _ k ..) fun _ => sim_fits s _ k ..) (Sim.pure _ _)
theorem paths_ok : (paths s e).Ok ((s.k + 2) / 2 ^ 256) := by
  have pl p (hp : plain p) : (paths s e).Plain (e p) := by
    rintro ⟨⟨a, _ | _⟩, k⟩ <;> exact (e.injective k ▸ hp :)
  have one (y : Node) : pr (unif Node) (· = y) = 1 / 2 ^ 256 := by rw [pr_eq_value, card_node]
  have k0 : (0 : ℝ) ≤ s.k := Nat.cast_nonneg _
  have runs {H a x T} (o : (paths s e).Opens H a x T) : ∃ π : Proof s, (π · |>.1) = x ∧
      (opens s (noted (H ∘ e)) a.1 a.2 π).1 = true ∧ T = (opens s (noted (H ∘ e)) a.1 a.2 π).2.map e := by
    obtain ⟨p, r⟩ := o
    have := (run_opens s e H a.1 a.2 _).symm.trans r
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨_, rfl, this.1, this.2.symm⟩
  have : Finite (Top s.k s.h s.kind) := by cases s.kind <;> unfold Top <;> infer_instance
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, fun H a x T o y hy => ?_, fun H a x T o y hy py => ?_,
    fun H a x T x' T' o o' => ?_, by positivity, ?_⟩
  · obtain ⟨π, -, t, rfl⟩ := runs o
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨-, f, i⟩ := opens_log s _ _ _ _ t
    rcases (i p).1 hp with ⟨j, h⟩ | h
    · rcases List.mem_cons.1 (reach_log .. ▸ h) with rfl | h
      · exact .inr ⟨⟨j, _⟩, rfl⟩
      · exact .inl (pl _ (leads_branch _ _ _ _ _ j p h).1)
    · exact .inl (pl _ ((fits_log s f).1 p h).1)
  · obtain ⟨π, -, t, rfl⟩ := runs o
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨l, f, i⟩ := opens_log s _ _ _ _ t
    rcases (i p).1 hp with ⟨j, h⟩ | h
    · rcases List.mem_cons.1 (reach_log .. ▸ h) with rfl | h
      · exact (py ⟨(a, .inl ⟨j, _⟩), rfl⟩).elim
      rcases (leads_branch _ _ _ _ _ j p h).2 with v | ⟨p', u, v⟩
      · rw [branch_fst] at v
        rcases (fits_log s f).2 j with ⟨p', u, w⟩ | ⟨d, w⟩
        · exact .inr ⟨_, List.mem_map_of_mem ((i p').2 (.inr u)), pl _ ((fits_log s f).1 p' u).1, p', rfl, (show H (e p) = _ from v) ▸ w⟩
        · have n : (π j).2 = [] := List.eq_nil_of_length_eq_zero ((l j).trans d)
          obtain rfl : p = _ := by simpa [branch, n, climb] using h
          exact .inl ⟨_, rfl, (show H (e _) = _ from v) ▸ w _ _⟩
      · exact .inr ⟨_, List.mem_map_of_mem ((i p').2 (.inl ⟨j, reach_log .. ▸ List.mem_cons_of_mem _ u⟩)),
          pl _ (leads_branch _ _ _ _ _ j p' u).1, p', rfl, v⟩
    · exact .inl ⟨p, rfl, ((fits_log s f).1 p h).2⟩
  · obtain ⟨π, rfl, t, rfl⟩ := runs o
    obtain ⟨π', rfl, t', rfl⟩ := runs o'
    obtain ⟨l, f, i⟩ := opens_log s _ _ _ _ t
    obtain ⟨l', f', i'⟩ := opens_log s _ _ _ _ t'
    refine or_iff_not_imp_left.2 fun n => ?_
    have ne : π ≠ π' := fun h => n (h ▸ rfl)
    obtain ⟨j, hj⟩ : ∃ j, (List.finRange s.k).find? (fun j => π j ≠ π' j) = some j := Option.isSome_iff_exists.1 <| by
      rw [List.find?_isSome]; simpa using Function.ne_iff.1 ne
    obtain ⟨hne, hb⟩ := first_differs s hj
    suffices ∃ u, Collides (H ∘ e) u ∧ u.1 ∈ (opens s (noted (H ∘ e)) a.1 a.2 π).2 ∧ u.2 ∈ (opens s (noted (H ∘ e)) a.1 a.2 π').2 ∧
        plain u.1 ∧ plain u.2 from let ⟨u, c, b, b', d, d'⟩ := this
      ⟨_, List.mem_append_left _ (List.mem_map_of_mem b), _, List.mem_append_right _ (List.mem_map_of_mem b'), pl _ d, pl _ d',
        e.injective.ne c.1, c.2⟩
    have idx := congrArg (indexI s (H ∘ e) a.1 a.2 j) hb
    rcases fits_clash _ f f' (j := j) idx with ⟨u, -, b, c, d⟩ | ⟨-, b⟩
    · exact ⟨u, b, (i _).2 (.inr c), (i' _).2 (.inr d), ((fits_log s f).1 _ c).1, ((fits_log s f').1 _ d).1⟩
    obtain ⟨w, u, c, b, d⟩ := (meet_reach s (H ∘ e) a.1 a.2 hb ((l j).trans (l' j).symm)).collides (by
      rw [reach_noted, reach_noted]; exact Prod.ext idx b) hne
    have z := (lastDiff_mem u).2
    rw [reach_log, reach_log, hb, List.zip_cons_cons] at z
    rcases List.mem_cons.1 z with rfl | z
    · exact (c.1 rfl).elim
    · exact ⟨w, c, (i _).2 (.inl ⟨j, b⟩), (i' _).2 (.inl ⟨j, d⟩), (leads_branch _ _ _ _ _ j _ (List.of_mem_zip z).1).1,
        (leads_branch _ _ _ _ _ j _ (List.of_mem_zip z).2).1⟩
  · have few (n : ℕ) (hn : n ≤ s.k + 2) (r : Fin n → Node) {E : Node → Prop} (h : ∀ y, E y → ∃ j, y = r j) :
        pr (unif Node) E ≤ (s.k + 2) / 2 ^ 256 := by
      refine (pr_mono _ fun y a => (h y a).imp fun j => (⟨Finset.mem_univ j, ·⟩)).trans
        ((pr_exists Finset.univ _ (fun j y => y = r j) fun j _ => (one _).le).trans ?_)
      have : (n : ℝ) ≤ s.k + 2 := by exact_mod_cast hn
      rw [Finset.card_univ, Fintype.card_fin, mul_one_div]; gcongr
    rintro x (t | pk)
    · by_cases k : ∃ p, t = e p
      · obtain ⟨p, rfl⟩ := k
        cases p with
        | parent l r => exact few 2 (by omega) ![l, r] fun y ⟨p', u, v⟩ => (by
            cases e.injective u; exact v.elim (⟨0, ·⟩) (⟨1, ·⟩))
        | roots r => exact few _ (by omega) r fun y ⟨p', u, v⟩ => (by cases e.injective u; exact v)
        | _ => exact few 0 (by omega) ![] fun y ⟨p', u, v⟩ => (by cases e.injective u; exact v.elim)
      · exact few 0 (by omega) ![] fun y ⟨p, u, _⟩ => (k ⟨p, u⟩).elim
    · by_cases k : ∃ y p, x = e p ∧ atKey s p y s.kind pk.2
      · obtain ⟨y, p, rfl, a⟩ := k
        refine few 1 (by omega) ![y] fun y' ⟨p', u, v⟩ => ⟨0, ?_⟩
        cases e.injective u
        exact atKey_one s v a
      · exact few 0 (by omega) ![] fun y h => (k ⟨y, h⟩).elim
/-- Counts of programs that draw nothing. -/
def plainCost (X : Type) : Cost (Prog X (Nodes X)) :=
  ⟨fun p n => Law.Plain (fun _ => true) p n, fun _ => trivial, Law.Plain.bind, Law.Plain.mono⟩
theorem unbiased : Unbiased := fun X Msg _ s e => by
  rw [show ((s.k + 3) / 2 ^ 256 : ℝ) = 1 / Fintype.card Node + (s.k + 2) / 2 ^ 256 by rw [card_node]; ring]
  refine Bias.main.2.2.1 X Node _ _ _ _ (paths s e) _ _ (paths_ok s e) fun pk m π => ⟨_, fun _ => rfl,
    (cost_verify s (plainCost X) (plain_oracle e) pk m π).bind (b := 0) fun _ => trivial, fun H L T r z hz => ?_⟩
  have hw := run_opens s e H pk m π
  rw [run_map, verify_opens, run_bind, hw] at r
  generalize opens s (noted (H ∘ e)) pk m π = u at r hw
  obtain ⟨b, U⟩ := u
  cases b <;> cases r
  · cases hz
  · cases List.mem_singleton.1 hz
    exact ⟨_, rfl, (π · |>.1), _, List.mem_append_right _ List.mem_cons_self, rfl, ⟨(π · |>.2), hw⟩,
      fun x hx _ => List.mem_append_left _ hx⟩
end Vrf.Hash.Walk
