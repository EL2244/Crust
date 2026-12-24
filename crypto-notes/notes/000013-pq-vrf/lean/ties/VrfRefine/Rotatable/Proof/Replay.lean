import VrfRefine.Rotatable.Proof.Model
/-! # The chain of challenges on a table -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Finset Vrf.Vole.Gadget Vrf.Vole.Shape Classical
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable (F : Form cap L)

/-- The first digest. -/
def firstOf (g : Table cap) (s : L.St) (σ : Word 128) (f : (shape T z).First) : ℕ := (val g (F.chain.first s σ f ())).1
theorem first_val (s σ f) : val g (F.chain.first s σ f ()) = (firstOf F g s σ f, 0) := by simp [firstOf]
theorem firstOf_eq (s) (p : vole.proof.First) (f : (shape T z).First)
    (layout : (p.layout.val.map fun x => (x.val[0]!.val, x.val[1]!.val)) = F.layout) (hl : p.commitments.val.length = 22528)
    (coms : ∀ i : Fin 11, ∀ j < 2048, dig p.commitments.val[2048 * i.val + j]! = (f.1 i (bits Fin.val j)).val)
    (fix : p.corrections.val.map (num ·.val) = List.ofFn fun i : Fin 11 => numb F.at' (f.2.1.1 ⟨i, trivial⟩))
    (garbled : p.garbled.val.map (num ·.val) = byProduct fun e => numb maskNo (f.2.2 e)) :
    firstOf F g s (wd p.salt) f = out g (first (val g (F.stmt s)) p) 0 256 := by
  simp only [firstOf, val_bind, val_map, val_H, first, firstPt, layout, fix, garbled, coms_eq _ hl f.1 coms, wd]
theorem one_val (h : ℕ) : val g (F.chain.one (h, 0)) = (fun (r : Fin 4) k => (Gf.ofWord (out g (.line h r (F.column k)) 0 128) : K), (0 : K)) := by
  simp only [val_map, val_all, val_H]; rfl
theorem second_val (h α β) (m : ℕ → Fin 2 → K) : val g (F.chain.second (h, 0) α β (m 0)) =
    (talk g z (out g (.second h (words α) (words β)) 0 256) m 0).1 := by simp only [val_bind, val_H, talk]
theorem chi_val (h) : val g (F.chain.chi h) = fun k => (Gf.ofWord (out g (.weight h.1 (F.con k)) 0 128) : K) := by
  simp only [val_map, val_all, val_H]; rfl
theorem third_val (h a a0) : val g (F.chain.third h a a0) = (out g (.third h.1 (a0.word :: words a)) 0 256, 0) := by
  simp only [val_map, val_H]
theorem last_val (h) (i : Fin (2 ^ 39)) : val g (F.chain.last h i) = let y := out g (.last h.1 (i / 128)) 0 128
    if out g (.last h.1 (i / 128)) 128 128 % 512 = 0 ∧ y / 2 ^ 121 = i % 128 then some (bits spotNo y) else none := by
  simp only [val_map, val_H, field_out g _ 137 128 9 le_rfl, field_out g _ 137 121 7 (by omega)]
  refine if_congr (and_congr (Eq.to_iff (congrArg (· = _) ?_)) (Eq.to_iff (congrArg (· = _) ?_))) (congrArg _ ((chal_eq ..).2 ?_)) rfl
  · rw [out, out, ← field_field _ 128 128 0 9 (by omega)]; simp [Bytes.field]
  · rw [out, out, ← field_field _ 0 128 121 7 (by omega), Bytes.field, Nat.mod_eq_of_lt]
    exact Nat.div_lt_of_lt_mul (field_lt _ 0 128)
  · simp only [out, Bytes.field, pow_zero, Nat.div_one]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
theorem words_range {n : ℕ} (a : Fin n → K) (f : ℕ → K) (h : ∀ i, a i = f i) : words a = ((List.range n).map f).map Gf.word := by
  rw [words, List.map_map, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun i _ => by simp [h]
theorem replay_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z A B : Type} {V : Z → Type} {C : Chain R V A B} {g s σ f q} {π : C.Later}
    {a M c b d l χ} (h1 : val g (C.first s σ f π.m0) = a) (h2 : val g (C.one a) = (M, c))
    (h3 : val g (C.second a π.α (R.beta s π.m0 M π.α q (S.lift π.c)) π.m1) = b)
    (h4 : val g (C.rounds R.more (fun r _ => π.msgs r) b [(c, π.m1)]) = (d, l)) (h5 : val g (C.chi d) = χ) :
    val g (C.replay s σ f q π) = val g (C.third d π.a (Rel.const (R.batch s π.m0 l χ) π.a q (S.lift π.c))) := by
  simp only [Chain.replay, val_bind, h1, h2, h3, h4, h5]
theorem replay_val [IsEmpty L.NQ] (s σ f c) (π : F.chain.Later) (m : ℕ → Fin 2 → K) (h1 : π.m1 = m 0) (hm : ∀ r, π.msgs r = m (r + 1)) :
    val g (F.chain.replay s σ f (tagsOf F c) π) =
      let Δ := G.lift π.c
      let h := firstOf F g s σ f
      let t := talk g z (out g (.second h (words π.α)
        (words fun r : Fin 4 => lineOf g h (F.ℓ + 8 + pads z) c r + π.α r * Δ)) 0 256) m z.steps.length
      let φ := Rel.batch (S := shape T z) L.rel s () t.2 fun k => Gf.ofWord (out g (.weight t.1.1 (F.con k)) 0 128)
      (out g (.third t.1.1 ((Rel.const (S := shape T z) φ π.a (tagsOf F c) Δ).word :: words π.a)) 0 256, 0) := by
  have β : ∀ h Δ, Rel.beta (S := shape T z) L.rel s () (fun r k => Gf.ofWord (out g (.line h r (F.column k)) 0 128)) π.α (tagsOf F c) Δ =
      fun r : Fin 4 => lineOf g h (F.ℓ + 8 + pads z) c r + π.α r * Δ := fun h Δ => funext fun r => congrArg (· + _) (lines_tagsOf F h c _ r)
  have r := fun h => val_rounds (g := g) F h m z.steps.length 0 (fun r _ => π.msgs r) (zero_add _) fun r => by rw [zero_add]; exact hm r
  refine (replay_of (first_val F s σ f) (one_val F _) ((congrArg₂ (fun b a => val g (F.chain.second _ π.α b a)) (β _ _) h1).trans (second_val F _ _ _ m))
    (by rw [h1]; exact r _)
    (chi_val F _)).trans (third_val F _ _ _)
theorem recover_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} {g σ} {π : Proof O} {s}
    (h : val g (O.T.regrow σ π.later.c π.opening) = some s) : ∃ t : S.Tapes,
    (∀ i j, (j = part π.later.c i → (t i j).1 = π.hidden i) ∧ (j ≠ part π.later.c i → t i j = val g (O.leaf σ i j (s i j)))) ∧
    ∀ r, corrected (rows s t π.later.c) π.fix π.later.c = r → val g (O.recover σ π) = some ((fun i j => (t i j).1, π.fix, π.garbled),
      tags r fun e => val g (O.hash σ (fun i j => (t i j).1) e (label r e)) + form e π.later.c • π.garbled e) := by
  refine ⟨fun i j => val g (if j = part π.later.c i then pure (π.hidden i, 0, 0) else O.leaf σ i j (s i j)),
    fun i j => ⟨fun d => by simp [d], fun d => by simp [d]⟩, ?_⟩
  rintro _ rfl
  simp only [Ops.recover, val_bind, h, val_map, val_allD, val_all, val_pure]
theorem recover_val {σ : Word 128} {S n} (hS : Closed g σ S) (hn : F.tape ≤ 64 * n) (π : Proof (F.ops 0)) (x : ℕ)
    (hc : π.later.c = bits spotNo x) (seed : ℕ → Word 128) (ho : π.opening = (tops (bits spotNo x) 1).map seed)
    (h : ∀ q ∈ copath (bits spotNo x), S q = some (seed q)) (short : (copath (bits spotNo x)).length ≤ 106)
    (fix : ℕ → ℕ) (hf : ∀ i, fix i < 2 ^ F.ℓ) (e : π.fix.1 = fun i => bits F.at' (fix i.1.val)) :
    let leaf := fun i j => leafAt g σ S n (22528 + 11 * j + i)
    let row := fun p => (∑ j ∈ range 2048, if j.testBit (p % 11) then bit (leaf (p / 11) (j ^^^ hid x (p / 11))).2 else 0) +
      bit x p • bit (fix (p / 11))
    ∃ c, (∀ (i : Fin 11) j, (c i j : Word 256).val = if index j = hid x i then (π.hidden i).val else (leaf i (index j)).1) ∧
      val g ((F.ops 0).recover σ π) = some ((c, π.fix, π.garbled), tags (rowsOf F row) fun e => bits maskNo
        (out g (.label σ (prodNo e) (numb F.at' (label (rowsOf F row) e))) 0 (masks z)) + form e (bits spotNo x) • π.garbled e) := by
  obtain ⟨s, e1, e2⟩ := trees_regrow (T := T) (z := z) hS _ seed h short
  obtain ⟨t, t1, t2⟩ := recover_of (O := F.ops 0) (π := π) (by rw [hc, ho]; exact e1)
  rw [hc] at t1 t2
  intro leaf row
  refine ⟨fun i j => (t i j).1, fun i j => ?_, (t2 (rowsOf F row) ?_).trans (by simp only [val_map, val_H])⟩
  · have : j = part (bits spotNo x : G.Chal) i ↔ index j = hid x i := by rw [hid, ← index_part]; exact ⟨congrArg _, index_inj⟩
    by_cases d : j = part (bits spotNo x : G.Chal) i
    · rw [if_pos (this.1 d)]; exact congrArg _ ((t1 i j).1 d)
    · rw [if_neg (this.not.1 d)]; exact (congrArg (·.1.val) ((t1 i j).2 d)).trans (leaf_val F 0 hn i j (e2 i j d)).1
  · rw [show π.fix = (_, π.fix.2) from Prod.ext e rfl]
    exact (congrArg (corrected · _ _) (rows_eq F 0 hn x s t fun i j d => ⟨e2 i j d, (t1 i j).2 d⟩)).trans (corrected_rowsOf F _ x fix hf _)
end VrfRefine.Rotatable
