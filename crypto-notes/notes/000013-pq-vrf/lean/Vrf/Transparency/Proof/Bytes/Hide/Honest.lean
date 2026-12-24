import Vrf.Transparency.Proof.Bytes.Hide.Inst
import Vrf.Vole.Padded.Main
/-! # The honest string, and the prover and simulator of the system in parts -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Sound Function Nizk
open scoped ENNReal
variable {cap cn : ℕ} {h : ∀ long, Builds long} {D t : ℕ}

theorem turn_holds {long e} {p p' : Pub} {l} {s : Shard e} {k : Keys2 long} (n : p.odd ≠ p'.odd) (o₁ : s.odd = if p.odd then p else p')
    (o₂ : s.even = if p.odd then p' else p) (rows : List.ofFn s.rows = if p.odd then l else l.map Prod.swap)
    (m : (Alternating.labelling (S := Word 127) Nets.E).rel (.rotate p p' l) k) : let κ (b : Bool) := if b = p.odd then k.2 else k.1
    Nets.E (κ false) s.odd.h = s.odd.c ∧ Nets.E (κ true) s.even.h = s.even.c ∧ ∀ r ∈ List.ofFn s.rows,
      r.2 = Nets.E (κ true) ((remask s.odd s.even).1 * Nets.E (κ false) r.1 + (remask s.odd s.even).2) := by
  rw [o₁, o₂, rows]
  obtain ⟨a, b, -, c⟩ : Nets.E k.1 p.h = p.c ∧ Nets.E k.2 p'.h = p'.c ∧ _ ∧
    ∀ r ∈ l, ∃ u, label Nets.E ⟨p.odd, k.1, p.α, p.β⟩ u = r.1 ∧ label Nets.E ⟨p'.odd, k.2, p'.α, p'.β⟩ u = r.2 := m
  by_cases o : p.odd = true
  · simp only [if_pos o, o, Bool.false_eq_true, if_false, if_true]
    exact ⟨a, b, fun r hr => (row_means o (by simpa [o] using n.symm) _ _ _).2 (c r hr)⟩
  · have o' := Bool.eq_false_iff.2 o
    simp only [if_neg o, o', Bool.true_eq_false, Bool.false_eq_true, if_false, if_true]
    refine ⟨b, a, fun r hr => ?_⟩
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    obtain ⟨u, c₁, c₂⟩ := c r hr'
    exact (row_means (by simpa [o'] using n.symm) o' _ _ _).2 ⟨u, c₂, c₁⟩
theorem shard_holds (ex : KeysExact) {long e} {s : Shard e} {κ : Bool → Key long}
    (m : Nets.E (κ false) s.odd.h = s.odd.c ∧ Nets.E (κ true) s.even.h = s.even.c ∧ ∀ r ∈ List.ofFn s.rows,
      r.2 = Nets.E (κ true) ((remask s.odd s.even).1 * Nets.E (κ false) r.1 + (remask s.odd s.even).2)) :
    let x : Bits (Task.Tail (keys long) Bool Empty) := fun | .inl (b, a) => (keys long).fill (cond b s.even s.odd) (κ b) a | .inr (a, _) => nomatch a
    (shards (h long) e).True s (Lists.inK K (Sum.elim 0 x)) ∧ Task.keys (keys long) x = κ := by
  intro x
  let A := (check (h long)).task Math.F320 Math.F320 (order e) (fun (s : Shard e) b => cond b s.even s.odd) (fun s => remask s.odd s.even) Shard.rows
  have f : x = A.fill (keys long) s κ := funext fun | .inl (_, _) => rfl | .inr (a, _) => nomatch a
  rw [f]
  exact (A.faithful (ex long)).1 s κ ⟨fun | false => m.1 | true => m.2.1, nofun,
    fun i => ((check (h long)).spec (remask s.odd s.even) κ (s.rows i)).2 (List.forall_mem_ofFn_iff.1 m.2.2 i)⟩
theorem honest (ex : KeysExact) (s : Bool × Claim) (ok : (jobOf (cap := cap) h D s).ok) (lv : Live s) {k : Keys2 s.1}
    (r : (Alternating.labelling (S := Word 127) Nets.E).rel s.2.says k) : let A := jobOf (cap := cap) h D s
    A.L.True A.s (Lists.inK K (Sum.elim 0 (A.fill k))) ∧ A.read (A.fill k) = k ∧ A.fill k ≠ 0 ∧ 128 ≤ A.F.ℓ := by
  obtain ⟨long, p | ⟨p, l⟩ | ⟨p, p', l⟩⟩ := s
  · have m := (Task.faithful (direct Pub Math.F320 Math.F320 _ 0) (ex long)).1 (p, nofun) (fun _ => k.1) ⟨fun _ => r.1, nofun, nofun⟩
    refine ⟨m.1, Prod.ext (congrFun m.2 ()) ((congrFun m.2 ()).trans r.2.1.symm),
      fun e => lv p (.head _) k.1 (funext fun a => congrFun e (.inl ((), a))), ?_⟩
    have := bits_le long; show _ ≤ 1 * stringBits long + 0 * 320; omega
  · have m := (Task.faithful (direct Pub Math.F320 Math.F320 _ l.length) (ex long)).1 (p, l.get) (fun _ => k.1)
      ⟨fun _ => r.1, fun i => r.2.2 _ (List.get_mem ..), nofun⟩
    refine ⟨m.1, Prod.ext (congrFun m.2 ()) ((congrFun m.2 ()).trans r.2.1.symm),
      fun e => lv p (.head _) k.1 (funext fun a => congrFun e (.inl ((), a))), ?_⟩
    have := bits_le long; show _ ≤ 1 * stringBits long + l.length * 320; omega
  · let s : Shard (l.length.log2 - 15) := rotate p p' (fun i => (l.map (·.1))[i.val]!) fun i => (l.map (·.2))[i.val]!
    have o₁ : s.odd = if p.odd then p else p' := by unfold s rotate; split <;> rfl
    have o₂ : s.even = if p.odd then p' else p := by unfold s rotate; split <;> rfl
    have m₀ := turn_holds (s := s) (k := k) ok.1 o₁ o₂ (rows_eq p p' ok.2.2) r
    have m := shard_holds (h := h) (s := s) (κ := fun b => if b = p.odd then k.2 else k.1) ex (by dsimp only at m₀ ⊢; exact m₀)
    refine ⟨m.1, Prod.ext ((congrFun m.2 (!p.odd)).trans (if_neg (by simp))) ((congrFun m.2 p.odd).trans (if_pos rfl)),
      fun e => lv s.odd (by rw [o₁]; split <;> simp [Claim.says, Says.pubs]) (if false = p.odd then k.2 else k.1)
        (funext fun a => congrFun e (.inl (false, a))), ?_⟩
    have := bits_le long; show _ ≤ 2 * stringBits long; omega
theorem mean_unif_prod' {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (g : α → β → γ → ℝ≥0∞) :
    mean (unif (α × β × γ)) (fun y => g y.1 y.2.1 y.2.2) = mean (unif α) fun a => mean (unif β) fun b => mean (unif γ) (g a b) := by
  rw [mean_unif_prod]; simp only [mean_unif_prod]
namespace Item
variable {x : Item cap} (pl : x.Plain) (hc : x.F.tape + 256 ≤ cap) (hn : cn ≤ 2 ^ 32)
def bytes (x : Item cap) (π : Proof x.O) : Bytes := x.F.encode (coins := 0) { π with }
def whole (x : Item cap) (cn : ℕ) (w : Bits x.T) : Run cap (Option (Whole x.O (x.F.faker cn))) :=
  sample (unif (Word 128)) >>= fun σ => Veil.tail (x.F.faker cn) x.s (x.L.say x.s (Sum.elim 0 w)) σ σ
theorem fake_whole (w : Bits x.T) : (x.O.fake (x.F.faker cn) (x.s, x.L.blank)).Same (Option.map Prod.fst <$> x.whole cn w) := by
  refine .trans (.trans (Prog.Same.sample_pure _ fun y => x.O.fake (x.F.faker cn) (x.s, y)).symm (.trans (fake_same x.O _ x.s fun l _ => ?_)
    (Prog.Same.sample_pure _ _))) (Veil.fake_tail _)
  obtain ⟨δ, e⟩ := x.L.padded x.s (Sum.elim 0 w) l
  exact (heard_shift (S := x.S) (a := x.L.say x.s _) (b := x.L.blank) rfl l δ e).symm
theorem sc_prove (hm : masks x.z ≤ 1476) (w : Bits x.T) (φ : Option Bytes → Run cap Prop) (T : Tb cap) :
    sc (law cap) ((sample (unif (Fin 2048 → Word 128)) >>= fun c => x.F.proveTo cn (read c) x.s w) >>= φ) T =
      mean (unif (Word 128)) fun σ => mean (unif (Word 128)) fun ρ => mean (unif (x.S.Mask → Bits x.S.Spare)) fun k =>
        sc (law cap) ((veil pl hc hn).root σ ρ >>= fun t => (veil pl hc hn).rest (x.L.say x.s (Sum.elim 0 w)) (Sum.elim 0 w) σ σ (t, k) >>=
          fun π => φ (π.map x.bytes)) T := by
  rw [LawfulMonad.bind_assoc, sc_sample, ← mean_unif_prod' , ← (x.even_coins hm).mean]
  refine congrArg _ (funext fun c => congrArg (sc _ · T) ?_)
  unfold Form.proveTo Veil.rest Veil.front
  rw [show (Sum.elim 0 w ∘ .inl : Bits x.S.Head) = 0 from funext (·.elim)]
  simp only [LawfulMonad.bind_assoc, bind_map_left, Option.map_map]
  rfl
end Item
end Vrf.Transparency.Bytes
