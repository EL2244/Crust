import NoAdvice.PublicKeys.PathHiding.FromGenerators
import NoAdvice.PublicKeys.PathHiding.Levels
import NoAdvice.PublicKeys.Notions
import ThreeXors.PublicKeys.PathHiding.PathHidingFromObfuscator

/-! # Path hiding from a compressing obfuscator

A generator and an obfuscator that is much smaller than a truth table give a path-hiding encoding of every tree program.
The encoding is chosen as in Three XORs, before anyone asks whether it is secure. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice.PathHiding
open Pke Pke.Keys Pke.Path Pke.Path.Pass Pke.Garble Pke.IndependentFactors Unif Fast

section Renaming
variable {α : Type} [HasInput α] {e : α → Unif.Tree} {St Out R E St' Out' R' E' : α → Type} {d : α → ℕ}
  [∀ a, Coded (St a)] [∀ a, Coded (E a)] [∀ a, Finite (R a)] [∀ a, Nonempty (R a)]
  {B : ∀ a, Encoding (St a) (Out a) (R a) (E a) (d a)}

/-- The coins and the values of an encoding may be renamed. -/
theorem hidesPaths_recode [∀ a, Coded (E' a)] [∀ a, Finite (R' a)] [∀ a, Nonempty (R' a)]
    {P : ∀ a, Program (St a) (Out a)} (h : HidesPaths e B P) (coins : ∀ a, R a ≃ R' a) (write : ∀ a, E a ≃ E' a)
    (time : PTime (ext e E) fun p => write p.1 p.2) : HidesPaths e (fun a => (B a).recode (coins a) (write a)) P :=
  hidesPaths_iff.2 <| (hidesPaths_iff.1 h).through (fun _ x => x) (fun a _ => write a) fun a (s, s', _) agree =>
    ⟨agree, law_equiv (coins a).symm fun ρ => write a ((B a).enc s ρ),
      law_equiv (coins a).symm fun ρ => write a ((B a).enc s' ρ)⟩

/-- The states and the outputs of the program may be renamed. -/
theorem hidesPaths_pullback [∀ a, Coded (St' a)] {P : ∀ a, Program (St' a) (Out' a)} (state : ∀ a, St' a ≃ St a)
    (output : ∀ a, Out' a ≃ Out a) (h : HidesPaths e B fun a => (P a).recode (state a) (output a))
    (time : PTime (ext e St') fun p => state p.1 p.2) : HidesPaths e (fun a => (B a).pullback (state a) (output a)) P :=
  hidesPaths_iff.2 <| (hidesPaths_iff.1 h).special (fun a (s, s', z) => (state a s, state a s', z))
    fun a _ agree => ⟨Program.AgreeOff.recode (state a) (output a) agree, rfl, rfl⟩

end Renaming

/-- A circuit of size m fits into the addresses that remain of l input bits after a child and a level of u bits. -/
theorem fits_addresses {d m l u : ℕ} (levels : 2 ^ u ≤ 2 * (d + 1)) (pos : 0 < m) (room : 4 * (d + 1) * m ≤ 2 ^ l) :
    u + 1 ≤ l ∧ m ≤ 2 ^ (l - (u + 1)) := by
  have all : m * 2 ^ (u + 1) ≤ 2 ^ l :=
    (Nat.mul_le_mul_left m (show 2 ^ (u + 1) ≤ 4 * (d + 1) by omega)).trans (Nat.mul_comm .. ▸ room)
  have fit : u + 1 ≤ l := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ pos).trans all)
  rw [← Nat.sub_add_cancel fit, pow_add 2 (l - _)] at all
  exact ⟨fit, Nat.le_of_mul_le_mul_right all (Nat.two_pow_pos _)⟩

variable {α : Type} {e small : α → Unif.Tree} {l n σ o d u w : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}

/-- The ten generators, and the net that computes one garbled gate. -/
theorem exists_kit (hn : PTime e n) (time : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2) (hσ : PTime e σ)
    (ho : PTime e o) (hd : PTime e d) (hu : PTime e u) (levels : PBound e fun a => 2 ^ u a) (hw : PTime e w)
    {P : ∀ a, Program (V (σ a)) (V (o a))} (hP : Program.Computed e P) :
    ∃ (Γ : α → Type) (_ : ∀ a, Coded (Γ a)) (_ : ∀ a, Fintype (Γ a))
      (K : ∀ a, Kit (n a) (u a) (w a) (σ a) (o a) (Γ a)), Kit.Computed e K ∧
      (∀ a, (K a).toProgram = P a ∧ (K a).depth = d a ∧ (K a).Fits ∧
        (len (Short (n a) (u a) (w a) (V (σ a)) (V (o a)) (Pass.Key (n a) (u a) (w a))) ≤ 2 ^ w a →
          Function.Injective (K a).place)) ∧
      ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (LooksUniform e' fun x => G (ψ x)) → SecureKit e' fun x => K (ψ x) := by
  obtain ⟨double, hdouble, s1⟩ := Generator.exists_stretch (Y := fun a => F2 → V (n a)) hn time (by ptime)
  obtain ⟨label, hlabel, s2⟩ := Generator.exists_stretch (Y := fun a => Label (n a)) hn time (by ptime)
  obtain ⟨gate, hgate, s3⟩ := Generator.exists_stretch (Y := fun a => F2 × (F2 → V (n a))) hn time (by ptime)
  obtain ⟨coin, hcoin, s4⟩ := Generator.exists_stretch (Y := fun _ => F2) hn time (.const F2)
  obtain ⟨block, hblock, s5⟩ := Generator.exists_stretch (Y := fun a => Piece (n a)) hn time (by ptime)
  obtain ⟨seed, hseed, s6⟩ := Generator.exists_stretch
    (Y := fun a => Kids (n a) × V (n a) × V (n a) × (F2 → F2 → V (n a))) hn time (by ptime)
  have short : PSpace e fun a => Short (n a) (u a) (w a) (V (σ a)) (V (o a)) (Pass.Key (n a) (u a) (w a)) := by ptime
  obtain ⟨place, hplace, inj⟩ := short.idx.exists_code_of_le hw
  let B (a : α) : Pass.Base (n a) (u a) (w a) (σ a) (o a) :=
    ⟨⟨double a, label a, gate a, coin a, block a, seed a⟩, P a, d a, place a⟩
  have hB : Base.Computed e B :=
    ⟨hn, hu, hw, hσ, ho, levels, hP, hd, hplace, hdouble, hlabel, hgate, hcoin, hblock, hseed⟩
  have cells : PSpace e fun a => Wiring (w a) × Piece (n a) := by ptime
  obtain ⟨Γ, _, _, net, gates, hnet, fits⟩ := exists_uNet (f := fun a => Pass.choose (B a).piece) (by ptime) cells
    (by ptime) hB.choose (i₀ := fun _ => .inl (.inl ())) (i₁ := fun _ => .inr (.inl ()))
    (PTime.const ()).inl.inl (PTime.const ()).inl.inr fun _ => Sum.inl_ne_inr
  have := cells.idx
  obtain ⟨lab, hlab, s7⟩ := Generator.exists_stretch
    (Y := fun a => Cell (Wiring (w a)) (Piece (n a)) → F2 → V (n a)) hn time (by ptime)
  obtain ⟨pad, hpad, s8⟩ := Generator.exists_stretch (Y := fun a => F2 → V (n a) × Pads (n a) (Γ a)) hn time (by ptime)
  obtain ⟨coins, hcoins, s9⟩ := Generator.exists_stretch (Y := fun a => Garble.Coins (n a) (Γ a)) hn time (by ptime)
  obtain ⟨pads, hpads, s10⟩ := Generator.exists_stretch (Y := fun a => Pads (n a) (Γ a)) hn time (by ptime)
  exact ⟨Γ, _, _, fun a => ⟨B a, lab a, pad a, coins a, pads a, net a⟩, ⟨hB, gates, hlab, hpad, hcoins, hpads, hnet⟩,
    fun a => ⟨rfl, rfl, fits a, inj a⟩, fun ψ hψ h => ⟨s1 ψ hψ h, s2 ψ hψ h, s3 ψ hψ h, s4 ψ hψ h, s5 ψ hψ h, s6 ψ hψ h,
      s7 ψ hψ h, s8 ψ hψ h, s9 ψ hψ h, s10 ψ hψ h⟩⟩

/-- The encoding that the components give, with its coins and values written as strings. -/
theorem exists_encoding_of_kit {b : α → ℕ} {Γ : α → Type} [∀ a, Coded (Γ a)] [∀ a, Fintype (Γ a)]
    {K : ∀ a, Kit (n a) (u a) (w a) (σ a) (o a) (Γ a)} {M : ∀ a, Maker (n a) (u a) (w a) (σ a) (o a) (b a) (Γ a)}
    (hK : Kit.Computed e K) (hM : Maker.Computed e M) (fits : ∀ a, (K a).Fits) (depth : ∀ a, (K a).depth = d a)
    {P : ∀ a, Program (V (σ a)) (V (o a))} (program : ∀ a, (K a).toProgram = P a) :
    ∃ (r' b' : α → ℕ) (B : ∀ a, Encoding (V (σ a)) (V (o a)) (V (r' a)) (V (b' a)) (d a)),
      PTime e r' ∧ PTime e b' ∧ Encoding.Computed e B ∧
      (∀ a, (K a).Serves (M a) → ∀ x ρ z, (B a).read ((B a).enc x ρ) z = (P a).value x z) ∧
      ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (∀ x, (K (ψ x)).Serves (M (ψ x))) → (Components e' fun x => (K (ψ x)).system (M (ψ x))) →
        HidesPaths e' (fun x => B (ψ x)) fun x => P (ψ x) := by
  obtain rfl : (fun a => (K a).depth) = d := funext depth
  obtain rfl : (fun a => (K a).toProgram) = P := funext program
  have := hK.hn
  have := hK.hw
  have := hM.hb
  have := Listed.cube hK.hw hM.addresses
  have := Listed.cube hK.hu hK.levels
  obtain ⟨r', coins, hr', hcoins⟩ := PSpace.exists_rename (e := e)
    (Y := fun a => (Pass.Group (u a) (w a) → Piece (n a)) × V (n a) × Kids (n a) × (V (w a) → F2)) (by ptime)
  obtain ⟨b', write, hb', hwrite⟩ := PSpace.exists_rename (e := e)
    (Y := fun a => View (n a) (u a) (w a) (Wiring (w a)) (Piece (n a)) (V (b a))) (by ptime)
  refine ⟨r', b', fun a => ((K a).system (M a)).encoding.recode (coins a) (write a), hr', hb',
    (hK.encoding hM).recode hcoins hwrite, fun a serves x ρ z => ?_, fun ψ hψ serves h => ?_⟩
  · simpa only [Encoding.recode, Equiv.symm_apply_apply] using! System.read_enc (Kit.exact (fits a) serves) x _ z
  · exact hidesPaths_recode (h.hidesPaths fun x => (serves x).depth_lt) (fun x => coins (ψ x)) (fun x => write (ψ x))
      (hwrite.pull ψ hψ).fwd

variable {St Out : α → Type} [∀ a, Bits (St a)] [∀ a, Coded (St a)] [∀ a, Coded (Idx (St a))] [∀ a, AddCommGroup (St a)]
  [∀ a, LinearBits (St a)] [∀ a, Bits (Out a)] [∀ a, Coded (Out a)] [∀ a, Coded (Idx (Out a))]
  [∀ a, AddCommGroup (Out a)] [∀ a, LinearBits (Out a)] {P : ∀ a, Program (St a) (Out a)}

/-- **Path-hiding encodings** (Proposition 20.4). There is a polynomial c such that every obfuscator O that saves the
factor c gives an encoding B of the program P. It is read without error, and wherever the generator and the obfuscator
are secure against algorithms, it hides paths from them. -/
theorem exists_encoding (hl : PTime small l) (hn : PTime small n)
    (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2) (hSt : PSpace small St) (hOut : PSpace small Out)
    (hd : PTime small d) (hP : Program.Computed small P) :
    ∃ c, PBound small c ∧ ∀ {e : α → Unif.Tree} (_ : PTree e small) (_ : PBound e fun a => 2 ^ l a) {s r b M : α → ℕ}
      {O : ∀ a, Obf (l a) (s a) (r a) (b a)} (_ : UObf e O M),
      ∃ (r' b' : α → ℕ) (B : ∀ a, Encoding (St a) (Out a) (V (r' a)) (V (b' a)) (d a)),
        PTime e r' ∧ PTime e b' ∧ Encoding.Computed e B ∧ (∀ a, Saves (O a) (M a) (c a) → (B a).Correct (P a) 0) ∧
        ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
          (∀ x, Saves (O (ψ x)) (M (ψ x)) (c (ψ x))) → (LooksUniform e' fun x => G (ψ x)) →
          (HidesCircuits e' fun x => O (ψ x)) → HidesPaths e' (fun x => B (ψ x)) fun x => P (ψ x) := by
  obtain ⟨σ, state, hσ, hstate⟩ := hSt.exists_rename
  obtain ⟨o, output, ho, houtput⟩ := hOut.exists_rename
  -- An input of the obfuscator consists of a child, a level of u bits, and the address of a gate.
  let u (a : α) : ℕ := (d a).log2 + 1
  have hu : PTime small u := hd.log2.succ
  have levels (a : α) : 2 ^ u a ≤ 2 * (d a + 1) := by
    rcases Nat.eq_zero_or_pos (d a) with zero | pos
    · simp [u, zero]
    · have := Nat.log2_self_le pos.ne'
      simp only [u, pow_succ]
      omega
  obtain ⟨Γ, _, _, K, hK, spec, safe⟩ := exists_kit hn time hσ ho hd hu
    (((PBound.const 2).mul (hd.pbound.add (.const 1))).of_le levels) (w := fun a => l a - (u a + 1))
    (hl.subNat hu.succ) (hP.recode hstate houtput)
  obtain ⟨c₀, hc₀, short⟩ := hK.exists_small
  obtain ⟨c₁, hc₁, hardwire⟩ := exists_hardwiring
    (f := fun a Δ z => (K a).parts.program Δ (ofAddress (u a) (l a - (u a + 1)) z)) hK.pSpace_data hK.pSpace_value
    hl (by ptime [hK.program, ptime_ofAddress hK.hu hK.hw])
  refine ⟨fun a => c₀ a + c₁ a + 1 + 4 * (d a + 1), by ptime, fun {e} le few s r b M O hO => ?_⟩
  obtain ⟨hl', hs, hr, hb, ⟨g, circuit, size⟩, heval⟩ := hO
  obtain ⟨g', C, hC, runs⟩ := circuit.exists_gates (by ptime)
  obtain ⟨code, pad, cut, hcode, hcut, wired⟩ := hardwire (fun a => a) le hs
  have hK' := hK.pull (fun a => a) le
  obtain ⟨X, hX, maker⟩ := exists_maker hK' (few.two_pow_of_le fun _ => Nat.sub_le ..) hl' (by ptime) hr hb hcode hC
    (eval := fun a x => cut a ((O a).eval (left x, right x))) (by ptime)
  obtain ⟨r', b', B, hr', hb', hB, reads, hides⟩ := exists_encoding_of_kit hK' hX (fun a => (spec _).2.2.1)
    (fun a => (spec _).2.1) fun a => (spec _).1
  -- If the obfuscator saves enough, then its circuit fits into the addresses.
  have good (a) (saves : Saves (O a) (M a) (c₀ a + c₁ a + 1 + 4 * (d a + 1))) : (K a).Serves (X a) ∧
      (∀ Δ, law ((X a).obf Δ) = law fun ρ => (O a).obf (code a Δ, ρ)) ∧ ∀ Δ Δ', (K a).parts.program Δ =
        (K a).parts.program Δ' → SameFunction (l a) (s a) (code a Δ) (code a Δ') := by
    obtain ⟨large, room, errs⟩ := saves
    obtain ⟨gates, run⟩ := runs a
    have square : s a ≤ (l a + s a + s a) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
    replace room : 4 * (d a + 1) * (4 * (l a + s a + s a) ^ 2 + r a + g' a + b a) ≤ 2 ^ l a :=
      (Nat.mul_le_mul (Nat.le_add_left ..) (le_trans (by gcongr) (size a))).trans room
    obtain ⟨fit, addresses⟩ := fits_addresses (levels a) (by omega) room
    obtain ⟨inv, table⟩ := wired a (by omega) (by omega)
    obtain ⟨obf, read, net⟩ := maker a
    have coins : (law fun (ρ : V (l a - (u a + 1)) → F2) (i : Fin (r a)) => ρ (bin _ i)) = unif _ :=
      law_restrict fun i j eq => Fin.ext (bin_injOn (by have := i.2; omega) (by have := j.2; omega) eq)
    refine ⟨⟨(spec _).2.1 ▸ Nat.lt_log2_self, fun Δ ρ => funext fun x => ?_,
      net addresses ((spec _).2.2.2 (by have := (short a).short; omega))⟩, fun Δ => ?_,
      fun Δ Δ' same => funext fun z => by rw [table, table, same]⟩
    · simp only [obf, read, run, left_append, right_append]
      rw [funext (errs.eq _ _ _), table, inv, ofAddress_address (by omega)]
    · rw [← law_comp coins]
      exact law_congr fun ρ => by simp only [obf, run]
  refine ⟨r', b', fun a => (B a).pullback (state a) (output a), hr', hb',
    hB.pullback (hstate.pull _ le) (houtput.pull _ le),
    fun a saves => Encoding.correct_pullback (reads a (good a saves).1),
    fun {γ _ e'} ψ hψ saves generator obfuscator => ?_⟩
  -- The obfuscator hides the programs of the nodes, and the generator makes the other components secure.
  have hKψ := hK'.pull ψ hψ
  have hXψ : Maker.Computed e' fun x => X (ψ x) := ⟨hX.hb.pull ψ hψ, hX.addresses.pull ψ hψ,
    ptime_along hX.obf _ hψ, ptime_along hX.eval _ hψ, hX.net.pull ψ hψ⟩
  have writes : PTime (ext e fun a => Data (n a) (u a) (l a - (u a + 1)) (σ a) (o a) (Γ a)) fun p => code p.1 p.2 :=
    (hcode.pull _ ptree_ext).eval (hK'.pSpace_data.read.pull _ ptree_ext) (by ptime) .var
  have := ptime_along writes ψ hψ
  have circuits : SecureGame e' fun x (c : Desc (l (ψ x)) (s (ψ x)) × Desc (l (ψ x)) (s (ψ x))) =>
    ⟨SameFunction _ _ c.1 c.2, law fun ρ => (O (ψ x)).obf (c.1, ρ), law fun ρ => (O (ψ x)).obf (c.2, ρ)⟩ := ⟨obfuscator⟩
  have programs : SecureGame e' fun x => obfuscatorGame ((K (ψ x)).system (X (ψ x))) :=
    circuits.special (fun x Δ => (code (ψ x) Δ.1, code (ψ x) Δ.2)) fun x Δ same =>
      have ⟨_, obf, table⟩ := good _ (saves x)
      ⟨table Δ.1 Δ.2 same, obf Δ.1, obf Δ.2⟩
  have serves (x) := (good _ (saves x)).1
  have paths := hides ψ hψ serves
    ((safe ψ (le.pull ψ hψ) generator).components hKψ hXψ (fun _ => (spec _).2.2.1) serves programs)
  exact hidesPaths_pullback (fun x => state (ψ x)) (fun x => output (ψ x)) paths (hstate.pull ψ (le.pull ψ hψ)).fwd

end NoAdvice.PathHiding
