import Vrf.Symmetric.Rows.Proof.Carry
import Vrf.Symmetric.Proof.Unique
import Vrf.Symmetric.AesSum.Keyed
import Vrf.Symmetric.AesMode.Main
import Vrf.Math.Whole
/-! # The listing games of the AES-sum and AES-mode rows -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vrf.Core.Proof Vole Aes
open Common hiding beside right
variable {In : Type}

theorem calls_mark {Q α : Type} {A : Q → Type} {o o' : Q → Bool} {p : Prog Q A α} {n} (h : Law.Calls o p n) (e : ∀ x, o' x = o x) :
    Law.Calls o' p n := (funext e : o' = o) ▸ h
theorem card_blk : Fintype.card Blk = 2 ^ 128 := by simp
theorem via_table {Z Y : Type} [Fintype Z] [Fintype Y] [Nonempty Y] (i : Fintype (Z → Y)) :
    Via (.random fun _ : Z => unif Y) (table (unif (Z → Y)) id) call := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim ..
  refine Via.of_law fun _ p => ext_mean fun φ => ?_
  rw [law_table, mean_bind, Env.mean_law]; exact (mean_pure ..).trans (Rewind.random_eq p (fun _ => none) φ)
theorem sum_world (In : Type) {α} (p : Prog _ (SumHash In) α) : (Env.random (sumLaw In)).law p = (sumSetting In).world.law p := by
  have a := Via.randomTwo (V := fun _ => Blk) (V' := fun _ => Blk × Blk) (fun _ => unif _) (fun _ => unif _) (μ := sumLaw In)
    (fun _ => rfl) (fun _ => rfl) _ p
  rw [via_self] at a
  rw [← a, (via_table inferInstance).onLeft _ _ p, show onLeft call = call from funext fun | .inl _ => via_call .. | .inr _ => rfl, via_self]; rfl
theorem sumListing : SumListing := fun In x B h n g m q b hn hq hg hl => by
  let C := sumSetting In
  have c := cut _ _ _ ((aesSum In).keyed id) B m b.list
  have e : sumLister In x m B = C.lister.run (C.padded x fun k => List.take m <$> B k) () :=
    congrArg (C.lister.run · ()) (funext fun pk => (Functor.map_map (List.take m) (·, x, []) (B pk)).symm)
  intro _ D
  rw [show D = _ from e, ← c.1]
  clear e D
  generalize (fun k => List.take m <$> B k) = B' at c
  have k : C.Budget (C.padded x B') h n g 0 := (AesSum.inFrame C x B').2 h n g
    (fun pk => calls_mark (o := onOracle Sum.isRight) (c.2.2 _ _ _ (b.calls pk)) fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl)
    (fun pk => calls_mark (o := onValue) (c.2.2 _ _ _ (b.ask pk)) fun | .inl _ | .inr (.output _) | .inr (.act _) | .inr (.peek _) => rfl)
    fun pk => calls_mark (o := onGuess) (c.2.2 _ _ _ (b.guess pk)) fun
      | .inl _ | .inr (.output _) | .inr (.act (.inr _)) | .inr (.peek _) => rfl | .inr (.act (.inl a)) => a.elim
  refine ⟨le_of_eq_of_le ((congrArg (fun l : PMF Prop => (l True).toReal) (sum_world In _)).trans (AesSum.inFrame C x B').1) (AesSum.classical.2.1 C _ h n g 0 q k card_blk card_blk hn hq hg hl), fun u hu => ?_⟩
  simpa only [mul_one] using AesSum.classical.2.2 C _ h n u m 1 k.hash k.ask
    (fun pk => Law.calls_map.2 (calls_mark (o := onOracle Sum.isLeft) (c.2.2 _ _ _ (hu pk)) fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl))
    (fun pk => Nizk.leaves_map_iff.2 (c.2.1 pk)) (fun _ _ => trivial) fun _ => Hop.calls_call _ le_rfl

/-! ## The AES mode -/
/-- The setting of section 4, at one table for the hash of seeds. -/
@[reducible] def modeSetting (In : Type) (g : Blk × Fin 2 → Blk × Blk) : AesMode.Setting where
  X := Blk
  A := Bits (Fin 192)
  A' := Blk
  Seed := Blk
  In := In
  xor x := funext fun i => CharTwo.add_self_eq_zero (x i)
  base s b := g (s, if b then 1 else 0)
@[reducible] def modeKeyed (C : AesMode.Setting) : Keyed C.Call C.Ans C.X :=
  ⟨C.PK, C.X, C.In, C.X, C.values.start, fun pk k x => C.value k pk x, id⟩
theorem mode_le (C : AesMode.Setting) (B) : (modeKeyed C).listing C.world B ≤ C.Sys.chance C.world C.lists B := by
  refine pr_le (whole_tabled (whole_beside (whole_table ..) (whole_random _)) _) fun g => ?_
  simp only [Quantum.Code.run, System.game, Math.fixed_seq, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun y hy => mean_mono _ fun r hr => ?_
  have nd (k pk x) : NoDraw (C.value k pk x) := fun _ _ => trivial
  let I (s : C.Sys.State) := ∀ x v, ⟨.output x, some v⟩ ∈ s.2.2 → v = val g (C.value s.2.1 s.1 x)
  have inv (p : Prog _ (Two C.Ans C.Sys.Reply) (List C.X)) (s) (i : I s) : ∀ r ∈ (fixed g (p.serve C.Sys.host s)).support, I r.2 := by
    induction p generalizing s with
    | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact i
    | draw d k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s i r hr
    | ask c k ih =>
      rcases c with c | e | (a | a) | a
      · exact ih (g c) s i
      · refine ih (some (val g (C.value s.2.1 s.1 e))) (s.1, s.2.1, ⟨.output e, _⟩ :: s.2.2) fun x v h => ?_
        rcases List.mem_cons.1 h with h | h
        · cases h; rfl
        · exact i x v h
      · exact a.elim
      · exact ih () (s.1, s.2.1, ⟨.act (.inr a), ()⟩ :: s.2.2) fun x v h => i x v ((List.mem_cons.1 h).resolve_left nofun)
      · exact a.elim
  obtain ⟨y', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (Math.fixed_map g _ _ ▸ hy)
  have i := inv _ _ (fun _ _ h => absurd h List.not_mem_nil) r hr
  have n2 : NoDraw (C.values.foretells () r.2) := noDraw_anyOf (by
    rintro (_ | ⟨⟨x | (a | a) | a, r⟩, L⟩); exacts [trivial, trivial, a.elim, fun _ _ => trivial, a.elim]) _
  rw [mean_ind_true, mean_ind_true, AesMode.Setting.lists, fixed_true _ (noDraw_map _ n2), fixed_true g (p := (modeKeyed C).lists r.1 r.2) trivial, val_map,
    System.foretells, val_anyOf]
  refine ind_mono (Or.imp_right fun ⟨x, v, l, s, fr, o⟩ => ⟨_, (List.mem_tails ..).2 s, ?_, congrArg some (i x v o).symm⟩)
  exact ⟨fun ⟨_, _, h⟩ => h, fr.2⟩
def seedAt (g : Blk × Fin 2 → Blk × Blk) : (c : (Blk × Fin 2 ⊕ Aes.PK × In) ⊕ Ciphers) →
    Prog _ (modeSetting In g).Ans (OnE In c)
  | .inl (.inl s) => pure (g s)
  | .inl (.inr x) => call (R := (modeSetting In g).Ans) (.inr x)
  | .inr c => call (R := (modeSetting In g).Ans) (.inl c)
theorem modeListing : ModeListing := fun In B => by
  refine ⟨fun E => ?_, fun u h n g m q hu b hq hl => ?_⟩
  · rw [listing_via _ (via_filled E aesBoth) (modeOn In) (kg := (aesMode In).keygen) (v := ((aesMode In).keyed id).value)]
    · simp only [computed_eq]
    · simp only [via_bind, via_sample, left_filled, via_map, via_call, filled, via_pure, map_pure, pure_bind, aesBoth, modeFn, add_comm]; rfl
    · intro pk k x
      simp only [via_bind, left_filled, via_map, via_call, filled, map_pure, aesBoth]
      exact congrArg (Prog.ask _) (funext fun e => congrArg (fun z => Prog.ret (aes 192 e.1 z + k)) (add_comm ..))
  · have c := cut _ _ _ (modeOn In) B m b.list
    rw [← c.1]
    generalize (fun k => List.take m <$> B k) = B' at c
    have v := (((((Via.randomTwo (fun _ : Blk × Fin 2 => unif (Blk × Blk)) (fun _ : Aes.PK × In => unif (Bits (Fin 192) × Blk))
      (V := fun _ => Blk × Blk) (V' := fun _ => Bits (Fin 192) × Blk) (μ := modeLaw In)
      (fun _ => rfl) (fun _ => rfl)).back (k := call) fun _ => via_call ..).onLeft (idealCipher (Bits (Fin 192) ⊕ Blk) Blk)).trans
      Via.assoc).trans Via.swap).trans (Via.swap.onLeft _)
    refine (v.pr _).trans_le (pr_le_of_fill (whole_tabled (whole_random _) _) fun t => ?_)
    rw [via_via, via_via, show (fun x => _) = seedAt t from funext fun x => ?_,
      run_via _ (modeOn In) (kg := (modeKeyed (modeSetting In t)).keygen) (v := (modeKeyed (modeSetting In t)).value) rfl fun _ _ _ => rfl]
    · refine (mode_le (modeSetting In t) _).trans (AesMode.listing192 _ _ u h n g m q ⟨fun pk => ?_, fun pk => ?_, fun pk => ?_, fun pk => ?_,
        fun pk => Nizk.leaves_via (c.2.1 pk) _⟩ (by simp) (by simp) hq hl)
      · exact calls_lifted (seedAt t) (o' := AesMode.Setting.ciphers _) (fun | .inl (.inl _) => trivial | .inl (.inr _) | .inr _ => Hop.calls_call _ le_rfl) (fun _ => le_rfl)
          (c.2.2 _ _ _ (hu pk))
      · exact calls_lifted (seedAt t) (o' := AesMode.Setting.hashes _) (fun | .inl (.inl _) => trivial | .inl (.inr _) | .inr _ => Hop.calls_call _ le_rfl) (fun _ => le_rfl)
          (c.2.2 _ _ _ (b.calls pk))
      · exact calls_lifted (seedAt t) (fun | .inl (.inl _) => trivial | .inl (.inr _) | .inr _ => Hop.calls_call _ le_rfl)
          (fun | .output _ | .act _ | .peek _ => le_rfl) (c.2.2 _ _ _ (b.ask pk))
      · exact calls_lifted (seedAt t) (fun | .inl (.inl _) => trivial | .inl (.inr _) | .inr _ => Hop.calls_call _ le_rfl)
          (fun | .output _ | .act (.inr _) | .peek _ => le_rfl | .act (.inl a) => a.elim) (c.2.2 _ _ _ (b.guess pk))
    · rcases x with (x | x) | x <;>
        simp only [onLeft, Via.assocMap, Proof.swap, left, via_call, Math.fill, seedAt] <;> rfl
end Vrf.Symmetric.Rows
