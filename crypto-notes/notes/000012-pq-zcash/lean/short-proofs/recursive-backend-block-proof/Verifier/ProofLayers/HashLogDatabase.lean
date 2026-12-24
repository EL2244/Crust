import Verifier.ProofLayers.ByteVerifierTrees
import TowerProofs.IopCompilation
/-! The chain of G in a log: transcripts are unique off collisions, and a safe set is left with chance ε a call (the database lemma). -/
set_option linter.deprecated false
namespace TerminalVerifier
open TowerProofs (Sig pick pick_eq pick_spec rf)
open UniformProbability (Pr Pr_mono Pr_false)
open Finset
/-- one class; a point names its cv and both halves -/
@[reducible] def σ : Sig In Cell := ⟨Unit, D4, fun _ => (), (·.2.d), fun z _ => {z.cv, z.dat.l, z.dat.r}⟩
/-- the part of the log below the digest d -/
def sub (B : Lg') (d : D4) : Lg' := σ.Reach B fun _ x => x = d
abbrev Nm := Dat × Lg'
def nmOf (B : Lg') (m : Dat) : Nm := (m, sub B m.l)
structure Rnd where (nm : List Nm) (msg : ByteArray) (c : Cell)
structure Tr where (hd : Nm) (rs : List Rnd) (nm : List Nm) (bl : List Dat)
def kind (z : In) : ℕ := z.tag.toNat % 256
noncomputable def unb (bl : List Dat) (n : ℕ) : ByteArray := (pick fun p => blocks88 p = bl ∧ p.size = n).getD .empty
noncomputable def Tr.push (B : Lg') (t : Tr) (z : In) (c : Cell) : Tr := if kind z = 1 then { t with bl := t.bl ++ [z.dat] }
  else if kind z = 9 then { t with nm := t.nm ++ [nmOf B z.dat] } else ⟨t.hd, t.rs ++ [⟨t.nm, unb t.bl (z.dat.r.b.toNat / 2 ^ 32), c⟩], [], []⟩
inductive Chn (B : Lg') : Tr → D4 → Prop
  | start {z c} : B (z, c) → kind z = 0 → Chn B ⟨nmOf B z.dat, [], [], []⟩ c.d
  | step {t z c} : Chn B t z.cv → B (z, c) → kind z ≠ 0 → Chn B (t.push B z c) c.d
variable {B : Lg'}
theorem same (h : ¬ σ.Col B) {z c z' c'} (a : B (z, c)) (b : B (z', c')) (e : c.d = c'.d) : z = z' ∧ c = c' := Prod.mk.inj (Sig.uniq h a b rfl e)
theorem Chn.uniq (h : ¬ σ.Col B) {t d t' d'} (a : Chn B t d) (b : Chn B t' d') (e : d = d') : t = t' := by
  induction a generalizing t' d' with
  | start m k => cases b <;> rename_i m' k' <;> obtain ⟨rfl, rfl⟩ := same h m m' e; exacts [rfl, (k' k).elim]
  | step _ m k ih => cases b <;> rename_i u m' k' <;> obtain ⟨rfl, rfl⟩ := same h m m' e; exacts [(k k').elim, by rw [ih u rfl]]
theorem under {P z c} (m : B (z, c)) (n : σ.Named B P () c.d) : σ.Reach B P (z, c) ∧ ∀ d ∈ [z.cv, z.dat.l, z.dat.r], σ.Named B P () d :=
  have r := Sig.Named.reach (e := (z, c)) n m; ⟨r, fun d x => .inr ⟨_, r, by simpa [Sig.W] using x⟩⟩
theorem nm_reach {P m} (n : σ.Named B P () m.l) : nmOf (σ.Reach B P) m = nmOf B m := congrArg (m, ·) (Sig.reach_reach fun _ _ e => e ▸ n)
theorem Chn.cl {P t d} (a : Chn B t d) (n : σ.Named B P () d) : Chn (σ.Reach B P) t d := by
  induction a with
  | start m k => have ⟨r, w⟩ := under m n; rw [← nm_reach (w _ (by simp))]; exact .start r k
  | step _ m k ih =>
    have ⟨r, w⟩ := under m n; have := Chn.step (ih (w _ (by simp))) r k
    rwa [Tr.push, nm_reach (w _ (by simp))] at this
variable (S : Nm → List Rnd → Prop)
def Bad (B : Lg') (e : In × Cell) : Prop := ¬ σ.Col B ∧ ∃ t, Chn B t e.1.cv ∧ S t.hd t.rs ∧ ¬ S t.hd (t.push B e.1 e.2).rs
variable {S}
theorem readout (h0 : ∀ h, S h []) {D} (hD : ¬ σ.Rb (Bad S) D) {t d} (a : Chn (· ∈ D) t d) : S t.hd t.rs := by
  induction a with
  | start => exact h0 _
  | @step t z c u m _ ih =>
    refine by_contra fun n => hD (.inr ⟨_, m, fun x => hD (.inl (x.mono fun _ => Sig.Reach.mem)), t, u.cl (.inl (by simp [Sig.W])), ih, fun x => n ?_⟩)
    revert x; unfold Tr.push; dsimp only; split_ifs <;> exact id
open Classical in
theorem toR {p : Cell → Prop} {ε : ℚ} (h : Pr p ≤ ε) : (#{y | p y} : ℝ) ≤ ε * Fintype.card Cell := by
  have : Nonempty Cell := ⟨real ⟨0, {}, {}⟩⟩
  rw [Pr, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at h; exact_mod_cast h
theorem cardD : Fintype.card D4 = 2 ^ 256 := by
  rw [Fintype.card_congr (eD.trans (e64.prodCongr (e64.prodCongr (e64.prodCongr e64))))]; simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
theorem wt : σ.Wt (1 / 2 ^ 256) 4 3 := by
  have w : ∀ z c, #(σ.win z c) ≤ 3 := fun _ _ => card_le_three
  refine ⟨by positivity, fun x d => ?_, fun c e => (@card_union_le _ (_) ..).trans (add_le_add (b := 1) (by simp) (w _ _)), fun x => w _ _⟩
  have : Pr (fun y : Cell => y.d = d) ≤ 1 / 2 ^ 256 := by
    refine (SampledLists.Pr_equiv (eC.trans (((Equiv.prodComm ..).prodCongr (.refl _)).trans (.prodAssoc ..))) fun y => y.1 = d).le.trans ((SampledLists.TerminalLayers.Pr_fst (· = d)).trans ?_)
    simp [Pr, cardD, filter_eq']; norm_num
  convert toR this; simp
theorem chain_bound {ε : ℚ} (e0 : 0 ≤ ε) (hs : ∀ h rs nm m, S h rs → Pr (fun c => ¬ S h (rs ++ [⟨nm, m, c⟩])) ≤ ε) {α Q} (A : TowerProofs.OP In (In × Cell) α)
    (hQ : ∀ H, (A.calls ((rf In Cell).ans H)).length ≤ Q) :
    (rf In Cell).Pr (fun H => σ.Rb (Bad S) ((rf In Cell).log H A ∅)) ≤ Q * (ε + 3 / 2 ^ 256) + 2 * Q ^ 2 / 2 ^ 256 := by
  have : Nonempty Cell := ⟨real ⟨0, {}, {}⟩⟩
  refine (TowerProofs.rb_bound wt (ε := ε) (by exact_mod_cast e0) (fun B z => ?_) A hQ).trans (by push_cast; linarith)
  refine toR ?_
  by_cases x : ∃ y, Bad S B (z, y)
  swap; · rwa [Pr_false fun y b => x ⟨y, b⟩]
  obtain ⟨_, n, t, u, s, -⟩ := x
  refine (Pr_mono fun y ⟨_, t', u', s', b⟩ => ?_).trans (hs t.hd t.rs t.nm (unb t.bl (z.dat.r.b.toNat / 2 ^ 32)) s)
  cases u.uniq n u' rfl; revert b; unfold Tr.push; dsimp only; split_ifs; exacts [fun b => (b s).elim, fun b => (b s).elim, id]
/-! Bytes. -/
theorem by8_lt (b i) : (by8 b i).toNat < 256 := by unfold by8; split; exacts [by simpa using UInt8.toNat_lt _, by simp]
theorem u32_nat (b i) : (u32 b i).toNat = (by8 b i).toNat + 256 * (by8 b (i + 1)).toNat + 65536 * (by8 b (i + 2)).toNat + 16777216 * (by8 b (i + 3)).toNat := by
  have := by8_lt b i; have := by8_lt b (i + 1); have := by8_lt b (i + 2); have := by8_lt b (i + 3)
  simp only [u32, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
theorem u32_lt (b i) : (u32 b i).toNat < 2 ^ 32 := by
  have := by8_lt b i; have := by8_lt b (i + 1); have := by8_lt b (i + 2); have := by8_lt b (i + 3); rw [u32_nat]; omega
theorem u64_nat (b i) : (u64 b i).toNat = (u32 b i).toNat + 4294967296 * (u32 b (i + 4)).toNat := by
  have := u32_lt b i; have := u32_lt b (i + 4)
  simp only [u64, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
theorem u32_inj {b b' i j} (h : (u32 b i).toNat = (u32 b' j).toNat) : ∀ k < 4, by8 b (i + k) = by8 b' (j + k) := by
  have := by8_lt b i; have := by8_lt b (i + 1); have := by8_lt b (i + 2); have := by8_lt b' j; have := by8_lt b' (j + 1); have := by8_lt b' (j + 2)
  rw [u32_nat, u32_nat] at h; intro k l; rw [← UInt64.toNat_inj]; interval_cases k <;> (try simp only [add_zero]) <;> omega
theorem u64_inj {b b' i j} (h : u64 b i = u64 b' j) : ∀ k < 8, by8 b (i + k) = by8 b' (j + k) := fun k l => by
  have h := congrArg UInt64.toNat h; have := u32_lt b i; have := u32_lt b' j; rw [u64_nat, u64_nat] at h
  by_cases c : k < 4; · exact u32_inj (by omega) k c
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c); simpa only [add_assoc] using u32_inj (i := i + 4) (j := j + 4) (by omega) k (by omega)
theorem ext8 {b b' : ByteArray} (s : b.size = b'.size) (h : ∀ i < b.size, by8 b i = by8 b' i) : b = b' :=
  ByteArray.ext_getElem s fun i u v => by have := h i u; simp only [by8, u, v, dite_true] at this; exact UInt8.toUInt64_inj.1 this
theorem ext64 {b b' : ByteArray} (s : b.size = b'.size) (h : ∀ i, 8 * i < b.size → u64 b (8 * i) = u64 b' (8 * i)) : b = b' :=
  ext8 s fun i u => by have := u64_inj (h (i / 8) (by omega)) (i % 8) (by omega); rwa [Nat.div_add_mod] at this
theorem D4.rd_inj {b b' i} (h : D4.rd b i = .rd b' i) : ∀ k < 4, u64 b (i + 8 * k) = u64 b' (i + 8 * k) := by
  simp only [D4.rd, D4.mk.injEq] at h; intro k l; interval_cases k; exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
theorem blocks_inj {b b' : ByteArray} (s : b.size = b'.size) (h : blocks88 b = blocks88 b') : b = b' := ext64 s fun i u => by
  rw [blocks88, blocks88, ← s, List.map_inj_left] at h
  have := h (i / 11) (List.mem_range.2 (by omega)); simp only [Dat.rd, D4.rd, Dat.mk.injEq, D4.mk.injEq, add_assoc, Nat.reduceAdd] at this
  rw [show 8 * i = 88 * (i / 11) + 8 * (i % 11) by omega]; have l : i % 11 < 11 := by omega
  generalize i % 11 = k at *; generalize u64 = f at *; casesm* _ ∧ _; interval_cases k <;> assumption
theorem unb_eq (p) : unb (blocks88 p) p.size = p := by rw [unb, pick_eq ⟨rfl, rfl⟩ fun b h => blocks_inj h.2 h.1]; rfl
/-! The interpreter writes such a chain. -/
inductive OP.Runs {α} (B : Lg') : OP α → α → Prop
  | ret {a} : Runs B (.ret a) a
  | ask {z c k a} : B (z, c) → Runs B (k c) a → Runs B (.ask z k) a
structure AT where (hd : Nm) (rs : List Rnd) (nm : List Nm) (m : ByteArray)
def ev (B : Lg') : Option AT → Ev → Option AT
  | _, .start m => some ⟨nmOf B m, [], [], .empty⟩
  | a, .nam m => a.map fun a => { a with nm := a.nm ++ [nmOf B m] }
  | a, .abs p => a.map fun a => { a with m := p }
  | a, .draw c => a.map fun a => ⟨a.hd, a.rs ++ [⟨a.nm, a.m, c⟩], [], .empty⟩
def Inv (B : Lg') (s : St) (A : Option AT) : Prop := ∀ a ∈ A, Chn B ⟨a.hd, a.rs, a.nm, blocks88 a.m⟩ s.st ∧ s.alen = a.m.size ∧ s.alen < 2 ^ 32
theorem kind_tg (y k h j g i cv m) : kind ⟨tgNode y k h j g i, cv, m⟩ = k % 256 := by simp only [kind, tgNode, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
theorem steps_r {β k r} : ∀ l s, OP.Runs B (St.steps (β := β) 1 k l s) r →
    ∃ s1, (k s1).Runs B r ∧ s1.alen = s.alen ∧ ∀ t, Chn B t s.st → Chn B { t with bl := t.bl ++ l } s1.st
  | [], s, h => ⟨s, h, rfl, by simp⟩
  | m :: l, s, .ask u h => have ⟨s1, a, b, c⟩ := steps_r l _ h
    ⟨s1, a, b, fun t x => by simpa [Tr.push, kind_tg] using c _ (.step x u (by simp [kind_tg]))⟩
theorem scan_r {β k r thr} {s : St} : ∀ f n, OP.Runs B (s.scan (β := β) thr k f n) r → (k none).Runs B r ∨ ∃ n c, B (s.pt thr n, c) ∧ pass thr c ∧ (k (some c)).Runs B r
  | 0, _, h => .inl h
  | f + 1, n, .ask u h => by split at h; exacts [.inr ⟨_, _, u, ‹_›, h⟩, scan_r f _ h]
theorem blk0 : blocks88 .empty = [] := by simp [blocks88]
theorem op_path {α} (p : Pg α) {a s'} : ∀ s A, Inv B s A → (p.op s).Runs B (.ok a, s') → ∃ l, p.Path B l a ∧ Inv B s' (l.foldl (ev B) A) := by
  induction p with intro s A i h <;> rw [Pg.op] at h
  | ret => cases h; exact ⟨[], .ret, i⟩
  | fail => cases h
  | read n k ih => split at h; exacts [(ih _ _ A (by exact i) h).imp fun _ => .imp_left (.read _ _), by cases h]
  | pre k ih => exact (ih _ _ A i h).imp fun _ => .imp_left (.pre _)
  | part y k ih => split at h; exacts [(ih _ _ A (by exact i) h).imp fun _ => .imp_left .part, by cases h]
  | ask t h j n cv m k ih => cases h; exact (ih _ _ A i ‹_›).imp fun _ => .imp_left (.ask _ _ ‹_›)
  | start cv m k ih =>
    split at h <;> cases h; rename_i z c u h
    have ⟨l, x, y⟩ := ih _ _ (ev B A (.start m)) (by rintro _ ⟨⟩; exact ⟨blk0 ▸ .start u (kind_tg ..), z, by simp [z]⟩) h
    exact ⟨_ :: l, .start _ x, y⟩
  | nam m k ih =>
    cases h; rename_i c u h
    have ⟨l, x, y⟩ := ih _ _ (ev B A (.nam m)) (fun _ e0 => by
      obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      exact ⟨by simpa [Tr.push, kind_tg] using Chn.step (by exact (i a e).1) u (by simp [kind_tg]), (i a e).2⟩) h
    exact ⟨_ :: l, .nam x, y⟩
  | abs p k ih =>
    split at h; swap; · cases h
    rename_i z; have ⟨s1, h, b, c⟩ := steps_r _ _ h
    have ⟨l, x, y⟩ := ih _ _ (ev B A (.abs p)) (fun _ e0 => by
      obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      have := c _ (i a e).1; rw [blocks88, ← (i a e).2.1, z.1] at this; exact ⟨this, b, b ▸ z.2⟩) h
    exact ⟨_ :: l, .abs x, y⟩
  | draw _ thr lo n k ih =>
    obtain h | ⟨n, c, u, v, h⟩ := scan_r _ _ h; · cases h
    have ⟨l, x, y⟩ := ih _ _ (ev B A (.draw c)) (fun _ e0 => by
      obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 e0; obtain ⟨i1, i2, i3⟩ := i a e
      have := Chn.step (by exact i1) u (by simp [St.pt, kind_tg])
      have w : (s.pt thr n).dat.r.b.toNat / 2 ^ 32 = a.m.size := by simp only [St.pt, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
      rw [Tr.push, if_neg (by simp [St.pt, kind_tg]), if_neg (by simp [St.pt, kind_tg]), w, unb_eq] at this
      exact ⟨blk0 ▸ this, rfl, by simp⟩) h
    exact ⟨_ :: l, .draw c v x, y⟩
end TerminalVerifier
#print axioms TerminalVerifier.chain_bound
#print axioms TerminalVerifier.op_path
