import Vrf.Lattice.Proof.Secrecy.OutputsSteps
/-! # The second game of step 7 is the ideal game -/
noncomputable section
namespace Vrf.Lattice.Secrecy.Out
open Classical Common Core Streams Claims Function Vrf.Math
variable {P : Params}

abbrev Below (P : Params) : Bytes ⊕ Input ⊕ Fin 1 × Input → Type :=
  Two (fun _ => P.Stream) (Two (fun _ => Fin P.m → Fin P.Q) fun _ => Output)
def place : Bytes ⊕ Input ⊕ Fin 1 × Input → Input ⊕ Bytes ⊕ Input
  | .inl p => .inr (.inl p) | .inr (.inl x) => .inl x | .inr (.inr e) => .inr (.inr e.2)
def vals (P : Params) : Value P ≃ (Fin P.m → Fin P.Q) := Equiv.piCongrRight fun _ =>
  ⟨fun a => ⟨a.val, ZMod.val_lt a⟩, fun i => i.val, fun a => ZMod.natCast_zmod_val a, fun i => Fin.ext (ZMod.val_cast_of_lt i.2)⟩
def recast : (c : Bytes ⊕ Input ⊕ Fin 1 × Input) → Tabs P (place c) → Below P c
  | .inl _, v => v | .inr (.inl _), v => vals P v | .inr (.inr _), v => v
theorem place_inj : Injective place := by
  rintro (p | x | ⟨i, x⟩) (p' | x' | ⟨i', x'⟩) e <;> simp_all [place]
  exact Subsingleton.elim ..
variable (rule : Rule) (g : (z : Input ⊕ Bytes ⊕ Input) → Tabs P z)
abbrev History := List (UserAct Input Seed 1 × Bool)
def opened (P : Params) (rule : Rule) (l : History) : Set Input := {x | System.Opened (S := user P rule) l (0, x)}
theorem mem_opened {l : History} {x} : x ∈ opened P rule l ↔
    (∃ l', (UserAct.corrupt 0, true) :: l' <:+ l) ∨ ∃ a, (UserAct.prove 0 x a, true) ∈ l := by
  refine ⟨fun ⟨l', s, o⟩ => ?_, fun o => ⟨l, List.suffix_rfl, ?_⟩⟩
  · rcases o with ⟨m, a, -⟩ | ⟨y, a, m, rfl | n⟩
    exacts [.inl ⟨m, a.trans s⟩, .inr ⟨a, s.subset m⟩, n.elim]
  · rcases o with ⟨m, a⟩ | ⟨a, m⟩
    exacts [.inl ⟨m, a, trivial⟩, .inr ⟨x, a, m, .inl rfl⟩]
theorem opened_prove (i x a) (l : History) : opened P rule ((.prove i x a, true) :: l) = insert x (opened P rule l) := by
  ext y; obtain rfl := Subsingleton.elim i 0
  simp only [mem_opened, Set.mem_insert_iff, List.suffix_cons_iff, List.mem_cons, exists_or]
  simp [or_left_comm]
theorem opened_corrupt (i) (l : History) : opened P rule ((.corrupt i, false) :: l) = opened P rule l := by
  ext y
  simp only [mem_opened, List.suffix_cons_iff, List.mem_cons, exists_or]
  simp
variable [NeZero P.q]
omit [NeZero P.q] in
def below (c) : Below P c := recast c (g (place c))
omit [NeZero P.q] in
def reads (l : History) : (c : (Bytes ⊕ Input) ⊕ Fin 1 × Input) →
    Two (Two (fun _ : Bytes => P.Stream) fun _ : Input => Fin P.m → Fin P.Q) (fun _ => Option Output) c
  | .inl (.inl p) => hashOf g p
  | .inl (.inr x) => vals P (g (.inl x))
  | .inr e => if System.Opened (S := user P rule) l e then some (g (.inr (.inr e.2))) else none
theorem fixed_under {α : Type} (l : History) (p : (user P rule).Reads (simulator P rule).V α) :
    fixed (below g) ((simulator P rule).under l p) = fixed (reads rule g l) p := by
  refine fixed_via _ _ _ ?_ p
  rintro ((p | x) | e) <;> try rfl
  simp only [reads]
  split_ifs <;> rfl
abbrev ideal := (simulator P rule).game fun _ => unif Output
theorem ideal_step (c) (u : (Public P × Notes P) × History) :
    fixed g (joint false c (u.1, opened P rule u.2)) =
      (fixed (below g) ((ideal rule).host c u)).map fun r => (r.1, r.2.1, opened P rule r.2.2) := by
  rcases c with p | e | (⟨i, x, rnd⟩ | i) | e
  · rw [joint_hash]
    erw [fixed_map, fixed_under, fixed_map, fixed_lookup (v := value g (fun x => false ∨ x ∈ opened P rule u.2) u.1.1.pk p), PMF.pure_map,
      PMF.pure_map, PMF.pure_map]
    · rfl
    unfold value named
    cases inputOf P u.1.1.pk 2 (fun x => p.drop (hashIn P u.1.1.pk x 2 []).length) p with
    | none => rfl
    | some x =>
      show fixed _ (if p = point P u.1.1.pk x (g (.inl x)) then _ else _) = _
      by_cases a : p = point P u.1.1.pk x (g (.inl x))
      · rw [if_pos a]
        show PMF.pure ((Option.map _ (if System.Opened (S := user P rule) u.2 (0, x) then _ else _)).getD _) = _
        by_cases b : System.Opened (S := user P rule) u.2 (0, x)
        · rw [if_pos b]; exact congrArg _ (if_pos ⟨.inr b, a⟩).symm
        · rw [if_neg b]; exact congrArg _ (if_neg fun n => b (n.1.resolve_left (by simp))).symm
      · rw [if_neg a]; exact congrArg PMF.pure (if_neg fun n : _ ∧ _ => a n.2).symm
  · show PMF.pure _ = (PMF.pure (some (g (.inr (.inr e.2))), u)).map _
    erw [PMF.pure_map]; rfl
  · rw [joint_prove]
    show _ = (fixed _ ((simulator P rule).under ((.prove i x rnd, true) :: u.2) (_ <$> _) >>= _)).map _
    erw [fixed_seq, fixed_under, fixed_map, fixed_simProve (g := reads rule g _) (g' := hashOf g) (H' := call)
      (c' := fun _ => pure (claimOf P (lift P (g (.inl x))))) rfl rfl, PMF.bind_map, PMF.map_bind, ← opened_prove (P := P) rule i x rnd]
    refine congrArg _ (funext fun r => ?_)
    symm; exact PMF.pure_map ..
  · show PMF.pure _ = (PMF.pure (none, u.1, (UserAct.corrupt i, false) :: u.2)).map _
    erw [PMF.pure_map, opened_corrupt (P := P) rule i]; rfl
  · exact e.elim
theorem ideal_eq (D : Player P Prop) : idealGame P rule D = chance P D false := by
  let L := ideal (P := P) rule
  let p : Prog _ (Below P) Prop := L.first () >>= fun y => (D y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2
  have a : idealGame P rule D = (Env.random (laws P)).Pr (p.via fun c => recast c <$> call (place c)) := by
    refine congrArg (fun l : PMF Prop => (l True).toReal) (((Vrf.Core.Proof.law_aside _ L.ν p).trans (Vrf.Core.Proof.law_random_two ..)).trans
      (Apart.rename (ν := laws P) place_inj recast ?_ p).symm)
    rintro (p | x | e)
    exacts [PMF.map_id _, unif_map_equiv (vals P), PMF.map_id _]
  refine a.trans (Vrf.Core.Proof.pr_eq (Vrf.Core.Proof.whole_tabled (Vrf.Core.Proof.whole_random _) _) fun g => congrArg (fun l : PMF Prop => l True) ?_)
  rw [fixed_chance, fixed_via g _ (below g) fun _ => rfl]
  have f : fixed (below g) (L.first ()) = (fixed (hashOf g) (uniformKey P)).map fun k => (fun _ => k.pk, (k, [], []), []) := by
    have : fixed (reads rule g []) (simulator P rule).start = (fixed (hashOf g) (uniformKey P)).map fun k => (fun _ => k.pk, k, [], []) := by
      simp only [simulator, uniformKey, fixed_seq, fixed_sample, fixed_pure, PMF.map_bind, PMF.pure_map]
      rw [fixed_via _ _ (hashOf g) fun _ => rfl]
      rfl
    erw [fixed_map, fixed_under, this, PMF.map_comp]; rfl
  erw [fixed_seq, f, PMF.bind_map]
  refine congrArg _ (funext fun k => ?_)
  have := fixed_abs (fun u : (Public P × Notes P) × History => (u.1, opened P rule u.2)) (fun _ => True)
    (fun c u _ => ⟨ideal_step rule g c u, fun _ _ => trivial⟩) (D fun _ => k.pk) ((k, [], []), []) trivial
  rw [show opened P rule [] = ∅ by ext; simp [mem_opened]] at this
  exact (fixed_seq ..).trans this
end Vrf.Lattice.Secrecy.Out
