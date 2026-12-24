import Vrf.Vole.AesHide.Proof.Pin
import Vrf.Vole.AesHide.Proof.Fake
import Vrf.Vole.AesHide.Statement.Two
import Vrf.Vole.Proof.ExplainParts
/-! # The two forms run alike, one on the tables and one on the pinned tables -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype
open scoped ENNReal
attribute [local irreducible] List.finRange
theorem pure_pure {α β : Type} {a : α} {b : β} {φ ψ} (h : φ a = ψ b) : mean (.pure a) φ = mean (.pure b) ψ := by
  rw [mean_pure, mean_pure, h]
section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g' g : (z : Z) → V z)
@[reducible] def skip : Ops R Z V := { O with C := { O.C with chi _ := pure 0, third h _ _ := pure h } }
/-- The steps on g' give what the steps with no third hash give on g. -/
structure Alike : Prop where
  leaf : ∀ σ i j s, val g' (O.leaf σ i j s) = val g (O.leaf σ i j s)
  hash : ∀ σ f e l, val g' (O.hash σ f e l) = val g (O.hash σ f e l)
  first : ∀ s σ f m, val g' (O.C.first s σ f m) = val g (O.C.first s σ f m)
  one : ∀ h, val g' (O.C.one h) = val g (O.C.one h)
  second : ∀ h a b m, val g' (O.C.second h a b m) = val g (O.C.second h a b m)
  rounds : ∀ a h l, val g' (O.C.rounds R.more a h l) = val g ((skip O).C.rounds R.more a h l)
  chi : ∀ h, val g' (O.C.chi h) = 0
  third : ∀ h a b, val g' (O.C.third h a b) = h
variable {O g' g}
def fro (π : Proof O) : Proof (skip O) := ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩
theorem Alike.look (a : Alike O g' g) (x σ c s d) : let v := val g' (O.look x σ c s d); let v' := val g ((skip O).look x σ c s d)
    v'.h = v.h ∧ ∀ t i o, (skip O).shown d v' t i o = fro (O.shown d v t i o) := by
  simp only [Ops.look, val_bind, val_pure, val_allD, val_all, val_ite, a.leaf, a.hash, a.first, a.one, a.second, a.rounds, a.third]
  exact ⟨trivial, fun _ _ _ => rfl⟩
theorem Alike.upto (a : Alike O g' g) (x w σ s k) : (val g ((skip O).upto x w σ s k)).1 = (val g' (O.upto x w σ s k)).1 ∧
    ∀ c t i o, (val g ((skip O).upto x w σ s k)).2 c t i o = fro ((val g' (O.upto x w σ s k)).2 c t i o) := by
  simp only [Ops.upto, val_bind, val_pure, val_allD, val_all, a.leaf, a.hash, a.first, a.one, a.second, a.rounds, a.chi, a.third]
  exact ⟨trivial, fun _ _ _ _ => rfl⟩
theorem Alike.accepts (a : Alike O g' g) {s σ f q} {π : Proof O} {e} (h₁ : ∀ s σ f m, trace g' (O.C.first s σ f m) = trace g (O.C.first s σ f m))
    (h₂ : ∀ h, trace g' (O.C.one h) = trace g (O.C.one h)) (h₃ : ∀ h a b m, trace g' (O.C.second h a b m) = trace g (O.C.second h a b m))
    (h₄ : ∀ a h l, trace g' (O.C.rounds R.more a h l) = trace g ((skip O).C.rounds R.more a h l)) (h₅ : ∀ h, trace g' (O.C.chi h) = [])
    (h₆ : ∀ h a b, e ∉ trace g' (O.C.third h a b)) (h₇ : ∀ h i, trace g' (O.C.last h i) = trace g (O.C.last h i)) :
    e ∈ trace g' (O.C.accepts s σ f q π.later) ↔ e ∈ trace g ((skip O).C.accepts s σ f q (fro π).later) := by
  simp only [Chain.accepts, Chain.replay, trace_bind, val_bind, val_pure, trace_pure, List.nil_append, List.mem_append, a.first, a.one,
    a.second, a.rounds, a.third, h₁, h₂, h₃, h₄, h₅, h₆, h₇, List.not_mem_nil, false_or]
  rfl
theorem search_skip (h rv l) : (skip O).search h rv l = O.search h rv l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Ops.search, ih]
    refine bind_congr fun x => ?_
    cases x with
    | none => rfl
    | some c => exact ite_congr rfl (fun _ => rfl) fun _ => bind_congr fun y => by cases y <;> rfl
end Any
variable {P : Params} {α : Type} (g : (z : Z P) → V P z)

def back (π : Proof (ops P)) : Proof (opsTwo P) := fro π
theorem loose (z : Z P) (h : linked z = false) : (third z).toNat ≤ 0 := by
  rcases z with z | z
  · cases z <;> first | exact le_rfl | cases h
  · exact le_rfl
theorem quiet {p : Prog (Z P) (V P) α} {k} (h : Cost third p k) (e : k = 0 := by simp) :
    val (pinT g) p = val g p ∧ trace (pinT g) p = trace g p :=
  trace_congr g p fun z hz => pinT_of (unmarked_trace g (e ▸ h.2).law z hz)
theorem quiet_first (s σ f m) : Cost third ((chain P).first s σ f m) (card (Fin 8) * 0 + 0) :=
  .bind (.all fun _ => cost_lane loose _) fun _ => .call _ le_rfl
theorem quiet_grow (σ a δ) : Cost third ((ops P).T.grow σ a δ) (∑ _ : Fin P.G.τ, 0) := .allD fun i => by
  generalize P.G.n i = n
  induction n with
  | zero => exact .pure _ _
  | succ n ih => exact ih.bind (b := 0) fun _ => (cost_split loose ..).mono (by simp)
theorem quiet_reveal (σ a δ c) : Cost third ((ops P).T.reveal σ a δ c) (∑ _ : Fin P.G.τ, 0) := .map (.allD fun i => by
  generalize part c i = j
  generalize P.G.n i = n at j
  induction n with
  | zero => exact .pure _ _
  | succ n ih => exact (ih _).bind (b := 0) fun _ => (cost_node loose ..).last)
theorem quiet_coins (s σ w) : Cost third ((ops P).coins s σ w) (0 + (card (Fin P.G.τ) * 0 + card P.S.Mask * 0)) :=
  .bind (.call _ le_rfl) fun _ => .bind (.all fun _ => cost_aes256 loose ..) fun _ => .last (.all fun _ => cost_aes256 loose ..)
theorem quiet_search (h) {rv} (hr : ∀ c, Cost third (rv c) 0) (l) : Cost third ((ops P).search h rv l) 0 := by
  induction l with
  | nil => exact .pure _ _
  | cons i l ih =>
    refine (cost_last loose h i).bind (b := 0) fun x => ?_
    cases x with
    | none => exact ih
    | some c => exact .ite ih ((hr c).bind (b := 0) fun y => by cases y; exacts [ih, .pure _ _])
theorem noDraw_verify_two (s) (π : Proof (ops P)) : NoDraw ((opsTwo P).verify s (back π)) :=
  noDraw_bind (noDraw_call _) fun σ => noDraw_bind (cost_recover loose σ π).1 fun y => by
    rcases y with _ | ⟨f, q⟩
    · trivial
    exact noDraw_bind (noDraw_bind (quiet_first _ _ _ ()).1 fun _ => noDraw_bind (cost_one loose _).1 fun _ =>
      noDraw_bind (noDraw_call _) fun _ => trivial) fun _ => noDraw_bind (cost_last loose ..).1 fun _ => trivial
theorem noDraw_two (x w) : NoDraw ((opsTwo P).prove x w) :=
  noDraw_prove_of _ x w trivial (fun _ _ => noDraw_call _) (fun s σ w => (quiet_coins s σ w).1) (fun σ a δ => (quiet_grow σ a δ).1)
    (fun σ i j s => (cost_leaf loose σ i j s).1) (fun σ f e l => (cost_label loose σ f e l).1) (fun s σ f m => (quiet_first s σ f m).1)
    (fun h => (cost_one loose h).1) (fun _ _ _ _ => noDraw_call _) (noDraw_rounds (chainTwo P) (fun _ _ => trivial) fun _ _ _ => trivial)
    (fun _ => trivial) (fun _ _ _ => trivial) (fun h i => (cost_last loose h i).1) fun σ a δ c => (quiet_reveal σ a δ c).1
variable (n : P.nh = 0)
include n
theorem pin_chi (h) : val (pinT g) ((ops P).C.chi h) = 0 ∧ trace (pinT g) ((ops P).C.chi h) = [] :=
  ⟨funext fun (k : Fin P.nh) => absurd k.2 (by omega), List.eq_nil_iff_forall_not_mem.2 fun e x => by
    have x : e ∈ trace (pinT g) (all fun k : Fin P.nh => P.toK <$> aes256 h k) := x
    obtain ⟨k, -⟩ := (mem_trace_all _ _).1 x
    exact absurd k.2 (by omega)⟩
theorem pin_alike : Alike (ops P) (pinT g) g :=
  ⟨fun _ _ _ _ => (quiet g (cost_leaf loose ..)).1, fun σ f _ _ => (quiet g (cost_label loose σ f ..)).1,
    fun _ _ _ m => (quiet g (quiet_first _ _ _ m)).1, fun _ => (quiet g (cost_one loose _)).1, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun h => (pin_chi g n h).1, fun _ _ _ => rfl⟩
theorem pin_prove (x w) : val g ((opsTwo P).prove x w) = (val (pinT g) ((ops P).prove x w)).map back := by
  have up := (pin_alike g n).upto x w
  change val g ((skip (ops P)).prove x w) = _
  rw [(skip (ops P)).parts.1, (ops P).parts.1]
  simp only [val_bind, (quiet g (quiet_coins ..)).1, (quiet g (quiet_grow ..)).1]
  refine (val_map ..).trans (Eq.trans ?_ (congrArg (Option.map back) (val_map ..)).symm)
  rw [(quiet g (quiet_search _ (fun _ => (quiet_reveal ..).mono (by simp)) _)).1, Option.map_map, search_skip, (up ..).1]
  exact congrArg (Option.map · _) (funext fun _ => (up ..).2 ..)
theorem pin_verify (s) (π : Proof (ops P)) (e) (t : third e.1 = false) :
    e ∈ trace (pinT g) ((ops P).verify s π) ↔ e ∈ trace g ((opsTwo P).verify s (back π)) := by
  have r (σ) := quiet g (cost_recover loose σ π)
  change e ∈ trace (pinT g) ((ops P).salt s π.sent >>= fun σ => (ops P).recover σ π >>= _) ↔
    e ∈ trace g ((ops P).salt s π.sent >>= fun σ => (ops P).recover σ π >>= _)
  rw [trace_bind, trace_bind, trace_bind, trace_bind, show val (pinT g) ((ops P).salt s π.sent) = val g ((ops P).salt s π.sent) from rfl,
    (r _).1, (r _).2]
  simp only [List.mem_append]
  refine or_congr (or_congr ?_ .rfl) .rfl
  rcases val g ((ops P).recover _ π) with _ | ⟨f, q⟩
  · rfl
  exact (pin_alike g n).accepts (fun _ _ _ m => (quiet g (quiet_first _ _ _ m)).2) (fun _ => (quiet g (cost_one loose _)).2)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun h => (pin_chi g n h).2) (fun _ _ _ x => by rw [List.mem_singleton.1 x] at t; cases t)
    fun _ _ => (quiet g (cost_last loose ..)).2
def madeBack {F : Faker (ops P)} (m : (ops P).Made F) : (opsTwo P).Made (twoFaker F) := ⟨m.σ, back m.π, m.note, m.h, m.plan⟩
theorem pin_fake (F : Faker (ops P)) (hF : ∀ σ π, fixed (pinT g) (F.note σ π) = fixed g (F.note σ π)) (s : P.St) (φ) :
    mean (fixed g ((opsTwo P).fake (twoFaker F) (say s))) φ =
      mean (fixed (pinT g) ((ops P).fake F (say s))) fun m => φ (m.map madeBack) := by
  rw [fake_parts (twoFaker F) (opsTwo P).parts g (say s) (sent := ()) (σ := g (.inl (.salt s))) rfl rfl,
    fake_parts F (ops P).parts (pinT g) (say s) (sent := ()) (σ := g (.inl (.salt s))) rfl rfl]
  refine mean_congr F.plan fun p _ => ?_
  change (F.found p).elim _ _ = _
  rcases F.found p with _ | y
  · rfl
  refine mean_congr (F.opening y.2) fun o _ => mean_congr _ fun d _ => ?_
  have t (σ c) : Cost third ((ops P).T.regrow σ c o) (nodeCalls P * 0) := (cost_trees loose ..).map
  have l (σ c s') : NoDraw ((opsTwo P).look (say s) σ c s' d) :=
    noDraw_bind (cost_leaves loose σ c d.2.2.1 s').1 fun _ => noDraw_bind (noDraw_all fun _ => (cost_label loose σ 0 _ _).1) fun _ =>
      noDraw_bind (quiet_first _ _ _ ()).1 fun _ => noDraw_bind (cost_one loose _).1 fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
  obtain ⟨σ, hσ⟩ : ∃ σ : (ops P).Salt, g (.inl (.salt s)) = σ := ⟨_, rfl⟩
  rw [hσ]
  refine (congrArg (mean · _) (fixed_bind_val g (t σ y.2).1 _)).trans
    (Eq.trans ?_ (congrArg (mean · _) (fixed_bind_val (pinT g) (t σ y.2).1 _)).symm)
  rw [(quiet g (t ..)).1]
  rcases val g ((ops P).T.regrow σ y.2 o) with _ | s'
  · exact pure_pure rfl
  refine (congrArg (mean · _) (fixed_bind_val g (l ..) _)).trans
    (Eq.trans ?_ (congrArg (mean · _) (fixed_bind_val (pinT g) (cost_look loose ..).1 _)).symm)
  have k := (pin_alike g n).look (say s) σ y.2 s' d
  rw [fixed_bind, fixed_bind, mean_bind, mean_bind, hF]
  erw [k.1, k.2]
  exact mean_congr _ fun _ _ => pure_pure rfl
end Vrf.Vole.Cipher
