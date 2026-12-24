import TowerProofs.SealTopNativeCheck
import TowerProofs.CoinUniform
/-! checkRef is sound for every proposal: if it passes on calls in B, every tree that follows the instructions is accepted. -/
namespace TowerProofs.GSeal.ImagePinning
open TowerField Rows SlotProgramsModel ReferenceVerifier
variable {B : In × Out → Prop} {tv : ℕ → List (List Q) → Q} {ρ : ℕ → Q}
theorem gd_ok {c : Prop} [Decidable c] {p : P} (h : (gd c p).Runs B true) : c ∧ p.Runs B true := by
  unfold gd at h; split at h; exacts [⟨‹_›, h⟩, nomatch h]
theorem ask_ok {z} {k : Out → P} (h : (OP.ask z k).Runs B true) : ∃ y, B (z, y) ∧ (k y).Runs B true := by cases h with | ask m h => exact ⟨_, m, h⟩
theorem ga_ok {c : Prop} [Decidable c] {z} {k : Out → P} (h : (gd c (.ask z k)).Runs B true) : c ∧ ∃ y, B (z, y) ∧ (k y).Runs B true := (gd_ok h).imp_right ask_ok
theorem tl {i l} (o : Holds tv ρ (i :: l)) : Holds tv ρ l := ⟨fun t m => o.1 t (.tail _ m), fun t m => o.2 t (.tail _ m)⟩
theorem hd {i l} (o : Holds tv ρ l) (a : ∀ t, .chk t ≠ i) (b : ∀ t, .nz t ≠ i) : Holds tv ρ (i :: l) := ⟨fun t m => o.1 t ((List.mem_cons.1 m).resolve_left (a t)), fun t m => o.2 t ((List.mem_cons.1 m).resolve_left (b t))⟩
theorem lt_ok : ∀ h i w k, (lt h i w k).Runs B true → ∃ d, Lt B h i w d ∧ (k d).Runs B true
  | 0, i, w, k, r => by obtain ⟨⟨a, b, c, d, e⟩, y, m, r⟩ := ga_ok r; have := Lt.leaf a b c m; rw [d, e] at this; exact ⟨_, this, r⟩
  | h + 1, i, w, k, r => by
    unfold lt at r; dsimp only at r; split at r
    · obtain ⟨u, t, r⟩ := lt_ok _ _ _ _ r; obtain ⟨⟨a, b, c, d⟩, y, m, r⟩ := ga_ok r
      have := Lt.one a b c m ‹_› (by rw [d]; exact t); rw [d] at this; exact ⟨_, this, r⟩
    · obtain ⟨u, t, r⟩ := lt_ok _ _ _ _ r; obtain ⟨v, s, r⟩ := lt_ok _ _ _ _ r; obtain ⟨⟨a, b, c, d⟩, y, m, r⟩ := ga_ok r
      have := Lt.two (w := w.take (12 * 2 ^ h)) (u := w.drop (12 * 2 ^ h)) a b c m (by rw [List.length_take]; omega) (by rw [Ne, List.drop_eq_nil_iff]; omega) (by rw [d]; exact t) (by rw [d]; exact s)
      rw [d, List.take_append_drop] at this; exact ⟨_, this, r⟩
theorem fls_ok {k} : ∀ n st ci pe, (fls k n st ci pe).Runs B true → ∃ st' ci' ws r, pe = ws ++ r ∧ (∀ z, z.cv = st' → ix z = ci' → Fl B st ci ws z) ∧ (k st' ci' r).Runs B true
  | 0, _, _, _, h => ⟨_, _, [], _, rfl, by rintro z rfl rfl; exact .nil, h⟩
  | n + 1, st, ci, pe, h => by
    obtain ⟨⟨a, b, c⟩, y, m, h⟩ := ga_ok h; obtain ⟨_, _, ws, r, e, f, h⟩ := fls_ok n _ _ _ h
    refine ⟨_, _, pe.take 8 ++ ws, r, by rw [List.append_assoc, ← e, List.take_append_drop], fun z u v => ?_, h⟩
    have := Fl.cons a m (by rw [b]; exact f z u v); rwa [b, c] at this
theorem mor_ok {z v n k} : ∀ m j, (mor ρ z v n k m j).Runs B true → (∀ i, j ≤ i → i < j + m → i < 255 ∧ ∃ y, B (setJ z (i + 1), y) ∧ ∀ t < 4, 1 + 4 * i + t < n → (toQ (y.lo.l ++ y.hi.l)).getD t 0 = ρ (v + (1 + 4 * i + t))) ∧ (k ()).Runs B true
  | 0, _, h => ⟨fun _ _ _ => by omega, h⟩
  | m + 1, j, h => by
    obtain ⟨y, a, h⟩ := ask_ok h; obtain ⟨b, h⟩ := gd_ok h; obtain ⟨c, h⟩ := mor_ok m _ h
    exact ⟨fun i u w => (Nat.eq_or_lt_of_le u).elim (fun e => e ▸ ⟨b.1, y, a, b.2⟩) fun u => c i u (by omega), h⟩
theorem cl_ok {l i k} : ∀ n d w cv, Cn B l i n w cv → (cl l i k n d w cv).Runs B true → ∃ w e, Cn B l i 0 w e ∧ (k w e).Runs B true
  | 0, _, _, _, c, h => ⟨_, _, c, h⟩
  | n + 1, _, _, _, c, h => by
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, y, m, h⟩ := ga_ok h
    have := Cn.next a1 a2 a3 a4 m (by rw [a5]; exact c); rw [a5] at this; exact cl_ok n _ _ _ this h
theorem col_ok {l i sd d k} (h : (col l i sd d k).Runs B true) : ∃ w e, Cn B l i 0 w e ∧ (k w e).Runs B true := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, y, m, h⟩ := ga_ok h
  have := Cn.first a1 a2 a3 a4 m; rw [a5] at this; exact cl_ok _ _ _ _ this h
theorem clb_ok {l i k w} : ∀ n h s c, Path B l i w h c → (clb l i k n h s c).Runs B true → ∃ e, Path B l i w (h + n) e ∧ (k e).Runs B true
  | 0, _, _, _, p, r => ⟨_, p, r⟩
  | n + 1, h, _, _, p, r => by
    obtain ⟨⟨a1, a2, a3, a4⟩, y, m, r⟩ := ga_ok r
    have := clb_ok n _ _ _ (.node a1 a2 a3 a4 m (by simp only [nd]; split <;> exact p)) r
    rwa [Nat.add_assoc, Nat.add_comm 1] at this
variable [Fintype Cell] {N : FStmt} {x : N.X} {sd : D} {γ : Type}
theorem go_ex {p : IOP (List K) Cell (List K) γ} {l o} (r : (cx0 1024 tv ρ (N.stm x)).Run p l o) :
    ∀ a st ci pe rts nr, Holds tv ρ l → (go (N.ly x) tv ρ sd l a st ci pe rts nr).Runs B true → Ex B N x p st ci pe rts nr o := by
  induction r with
  | ret => intro a st ci pe rts nr _ h; unfold go at h; generalize e : decide (2 ≤ nr) = b at h; cases h; exact .ret (of_decide_eq_true e)
  | snd _ ih => exact fun _ _ _ _ _ _ O h => .send _ (by simp [cx0, fl_len, Cx.vals]) (ih _ _ _ _ _ _ (tl O) h)
  | snd2 _ ih => exact fun _ _ _ _ _ _ O h => ih _ _ _ _ _ _ (hd (tl (tl O)) nofun nofun) (by simpa only [go, vals, List.append_assoc, ← fl_append, ← List.map_append, List.range'_append_1] using h)
  | nonce _ ih => exact fun _ _ _ _ _ _ O h => .send [] rfl (ih _ _ _ _ _ _ O (by rw [List.append_nil]; exact h))
  | lag _ ih => exact fun _ _ _ _ _ _ O h => .send _ (gd_ok h).1 (ih _ _ _ _ _ _ _ (tl O) (gd_ok h).2)
  | stm _ ih =>
    intro _ _ _ _ _ _ O h; obtain ⟨⟨c, d, a, b⟩, h'⟩ := gd_ok h; subst c d
    exact .stm _ a (.rds le_rfl (ih (fun i u => (congrArg (·.getD i 0) b).trans (by simp [vals, u, cx0])) _ _ _ _ _ _ (tl O) h'))
  | com _ ih =>
    intro _ _ _ _ _ _ O h; obtain ⟨_, _, ws, _, e, f, h⟩ := fls_ok _ _ _ _ h; obtain ⟨⟨a, rfl, b, c⟩, y, m, h⟩ := ga_ok h
    rw [List.append_nil] at e
    exact .commit a (e ▸ f _ rfl c) b m (by rw [c]; exact ih _ _ _ _ _ _ (tl O) h)
  | @coin G v n _ _ _ _ _ ih =>
    intro _ _ _ _ _ _ O h; obtain ⟨_, _, ws, r, rfl, f, h⟩ := fls_ok _ _ _ _ h; obtain ⟨⟨a, b, c, d⟩, y, m, h⟩ := ga_ok h
    obtain ⟨e, h⟩ := gd_ok h; obtain ⟨u, h⟩ := mor_ok _ _ h
    refine .coin (f _ rfl c) (by rw [List.append_assoc]; exact congrArg _ (by conv_lhs => rw [← List.take_append_drop r.length (w8 _), d])) a b m fun s ⟨s1, s2⟩ => ?_
    rw [c]; subst s1
    refine ih s e.1 (fun i t => ((cx0_std 1024 _ _ _).cw s i).trans ?_) _ _ _ _ _ _ (tl O) h
    obtain _ | i := i
    · exact e.2
    · obtain ⟨w, y', q, z⟩ := u (i / 4) (by omega) (by omega)
      have := z (i % 4) (by omega) (by omega); rw [show 1 + 4 * (i / 4) + i % 4 = i + 1 by omega, ← s2 ⟨i / 4, by omega⟩ y' w q] at this
      simpa [ReferenceVerifier.cw, sqz, show i / 4 < 1024 by omega, show ¬ i + 1 + 1 < 2 by omega, cx0] using this
  | opn0 _ ih => intro _ _ _ _ _ _ O h; unfold go at h; split at h; exacts [ih _ _ _ _ _ _ (tl O) (gd_ok h).2, nomatch h]
  | opn _ ih =>
    intro _ _ _ _ _ _ O h; unfold go at h; split at h; swap; cases h
    next r e =>
    obtain ⟨a, h⟩ := gd_ok h; obtain ⟨w, d, c, h⟩ := col_ok h; obtain ⟨_, q, h⟩ := clb_ok _ _ _ _ (.col c) h; obtain ⟨⟨b0, b1, b2, b3, b4⟩, h'⟩ := gd_ok h
    rw [Nat.zero_add, b0] at q
    exact .read a.1 a.2 e b4 b3 b1 q ((show _ = _ from b2) ▸ ih _ _ _ _ _ _ (hd (tl O) nofun nofun) (by unfold go; rw [e]; dsimp only; rw [gd, if_pos a]; exact h'))
  | chk _ ih => exact fun _ _ _ _ _ _ O h => ih (O.1 _ (.head _)) _ _ _ _ _ _ (tl O) h
  | nz _ ih => exact fun _ _ _ _ _ _ O h => ih (O.2 _ (.head _)) _ _ _ _ _ _ (tl O) h
theorem checkRef_ok {nb test ref b} (e : ∀ ρ, test ρ = true → Holds tv ρ ref) (h : (checkRef (N.ly x) tv nb test ref b).Runs B true) :
    ∃ ρ, ∀ {γ : Type} (p : IOP (List K) Cell (List K) γ) o, (cx0 1024 tv ρ (N.stm x)).Run p ref o → Top B N x p o := by
  obtain ⟨d, t, h⟩ := lt_ok _ _ _ _ h; obtain ⟨y, a, h⟩ := ask_ok h; obtain ⟨z, h⟩ := M.ok _ _ _ h
  exact ⟨_, fun p o r => ⟨d, y, t, a, go_ex r _ _ _ _ _ _ (e _ (gd_ok h).1) (gd_ok h).2⟩⟩
#print axioms checkRef_ok
end TowerProofs.GSeal.ImagePinning
