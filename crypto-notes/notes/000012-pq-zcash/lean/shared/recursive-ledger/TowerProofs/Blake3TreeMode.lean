import TowerProofs.Blake3KeyedHash
/-! BLAKE3 on any number of whole words (chunks and parents), keyed or plain. -/
namespace TowerProofs.BlakeCipher
open TowerField Rows
variable (π : Par)
def call (cv : D) (t len fl : ℕ) (a b : D) : In := ⟨cv, ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, .ofNat 64 t, .ofNat 64 (len + 2 ^ 32 * fl)⟩, a, b⟩
def cv (p : OP In Out In) : OP In Out D := p.bind fun z => .ask z fun y => .ret (low y)
variable (k : Bool) (key : D)
/-- chunk t: n full blocks, then nb bytes; flags START 1, END 2, PARENT 4, ROOT 8, KEYED 16 -/
def chunk (t nb : ℕ) (rt : Bool) : ℕ → Bool → D → List K → OP In Out In
  | 0, f, c, m => .ret (call c t nb (16 * k.toNat + 8 * rt.toNat + 2 + f.toNat) (.of (m.getD · 0) 0) (.of (m.getD · 0) 4))
  | n + 1, f, c, m => .ask (call c t 64 (16 * k.toNat + f.toNat) (.of (m.getD · 0) 0) (.of (m.getD · 0) 4)) fun y => chunk t nb rt n false (low y) (m.drop 8)
def tree : ℕ → ℕ → Bool → List K → OP In Out In
  | 0, t, rt, m => chunk k t (8 * (m.length - 8 * ((m.length - 1) / 8))) rt ((m.length - 1) / 8) true key m
  | h + 1, t, rt, m => if m.length ≤ 128 * 2 ^ h then tree h t rt m else
      (cv (tree h t false (m.take (128 * 2 ^ h)))).bind fun l => (cv (tree h (t + 2 ^ h) false (m.drop (128 * 2 ^ h)))).bind fun r =>
        .ret (call key 0 64 (16 * k.toNat + 8 * rt.toNat + 4) l r)
def b3 (m : List K) : OP In Out D := cv (tree k key 32 0 true m)
theorem fl_bits : ∀ n ≤ 8, ∀ k r p e f : Bool, let d := BitVec.ofNat 64 (8 * n + 2 ^ 32 * (16 * k.toNat + 8 * r.toNat + 4 * p.toNat + 2 * e.toNat + f.toNat))
    d.toNat < 2 ^ 40 ∧ d.getLsbD 34 = p ∧ d.getLsbD 32 = f ∧ d.getLsbD 35 = r ∧ d.toNat % 2 ^ 32 / 8 = n := by decide +kernel
theorem call_spec {n t} (hn : n ≤ 8) (r p e f : Bool) (ht : t < 2 ^ 32) (h0 : r → t = 0) (c a b) :
    let z := call c t (8 * n) (16 * k.toNat + 8 * r.toNat + 4 * p.toNat + 2 * e.toNat + f.toNat) a b
    srt π z.ct = (if p then .par r else if f then .start r else .more r) ∧ own π z = (z, 0) ∧ words [z] = (a.l ++ b.l).take n := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := fl_bits n hn k r p e f
  intro z
  have tc : z.ct.c.toNat = t := Nat.mod_eq_of_lt (ht.trans (by decide))
  have ng : ¬ IsG z.ct := fun g => by
    have : r = true := a4.symm.trans (congrArg (·.getLsbD 35) g.2.2)
    have := g.2.1; rw [tc, h0 ‹_›] at this; omega
  have s : srt π z.ct = _ := (if_neg ng).trans (if_pos ⟨rfl, rfl, tc ▸ ht.trans (by decide), a1⟩)
  rw [show z.ct.d.getLsbD 34 = p from a2, show z.ct.d.getLsbD 32 = f from a3, show z.ct.d.getLsbD 35 = r from a4] at s
  refine ⟨s, own_plain π (by rw [s]; cases p <;> cases f <;> simp) ?_, by simp only [words, List.flatMap_singleton]; exact congrArg (List.take · _) a5⟩
  cases r
  · exact .inl a4
  · exact .inr (.inl (by show BitVec.ofNat 64 t = 0; rw [h0 rfl]; rfl))
theorem take_of {n} (hn : n ≤ 8) {m : List K} (hm : n ≤ m.length) : ((D.of (m.getD · 0) 0).l ++ (D.of (m.getD · 0) 4).l).take n = m.take n := by
  simp only [D.of, D.l]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have : i < 8 ∧ i < m.length := by simp at h2; omega
  obtain ⟨h8, hl⟩ := this
  interval_cases i <;> simp [List.getD, hl]
variable {π k key}
def Res (π : Par) (B : Log In (Cell π)) (rt : Bool) (w : List K) (z : In) : Prop :=
  ∃ s, (links π).Den B s z ∧ words s = w ∧ (sig π).cls z = .inl (if rt then .fin else .inner) ∧ own π z = (z, 0)
def ResD (π : Par) (B : Log In (Cell π)) (rt : Bool) (w : List K) (d : D) : Prop := ∃ e, B e ∧ (e.2.1 0).lo = d ∧ Res π B rt w e.1
theorem Res.ask {B rt w z y} (h : Res π B rt w z) (q : prim π B (z, y)) : ResD π B rt w (low y) :=
  have ⟨c, c1, c2⟩ := prim_own π h.choose_spec.2.2.2 q; ⟨(z, c), c1, congrArg Out.lo c2, h⟩
theorem cv_res {B rt w p d} (h : ∀ z, p.Runs (prim π B) z → Res π B rt w z) (r : (cv p).Runs (prim π B) d) : ResD π B rt w d := by
  obtain ⟨z, a, b⟩ := OP.runs_bind.mp r
  cases b with | ask q b => cases b; exact (h z a).ask q
theorem chunk_res {B t r} {rt : Bool} (hr : r ≤ 8) (ht : t < 2 ^ 32) (h0 : rt → t = 0) : ∀ n (f : Bool) c (m w : List K) z, m.length = 8 * n + r →
    (if f then w = [] else ResD π B false w c) → (chunk k t (8 * r) rt n f c m).Runs (prim π B) z → Res π B rt (w ++ m) z := by
  have one : ∀ {n} (hn : n ≤ 8) (f e u : Bool) c (m w : List K), (u → t = 0) → n ≤ m.length → (if f then w = [] else ResD π B false w c) →
      Res π B u (w ++ m.take n) (call c t (8 * n) (16 * k.toNat + 8 * u.toNat + 4 * false.toNat + 2 * e.toNat + f.toNat) (.of (m.getD · 0) 0) (.of (m.getD · 0) 4)) := by
    intro n hn f e u c m w hu hm h
    obtain ⟨a, b, g⟩ := call_spec π k hn u false e f ht hu c (.of (m.getD · 0) 0) (.of (m.getD · 0) 4)
    rw [take_of hn hm] at g
    cases f
    · obtain ⟨e, e1, rfl, s, e4, rfl, e3, -⟩ := h
      exact ⟨s ++ [_], .more (by simp only [links, a]; rfl) (e3.trans (by simp only [links, a]; rfl)) e1 e4, by rw [← g]; simp [words], by simp only [a]; rfl, b⟩
    · cases h; exact ⟨[_], .start (by simp only [links, a]; rfl), g, by simp only [a]; rfl, b⟩
  intro n
  induction n with
  | zero =>
    intro f c m w z l h run; cases run
    have := one hr f true rt c m w h0 (by omega) h
    rwa [List.take_of_length_le (by omega)] at this
  | succ n ih =>
    intro f c m w z l h run
    cases run with | ask q run =>
    have := ih false _ _ _ z (by simp; omega) ((one (le_refl 8) f false false c m w nofun (by omega) h).ask q) run
    rwa [List.append_assoc, List.take_append_drop] at this
theorem tree_res {B} : ∀ h t (rt : Bool) (m : List K) z, t + 2 ^ h ≤ 2 ^ 32 → (rt → t = 0) → (tree k key h t rt m).Runs (prim π B) z → Res π B rt m z
  | 0, t, rt, m, z, ht, h0, r => chunk_res (by omega) (by omega) h0 _ true key m [] z (by omega) rfl r
  | h + 1, t, rt, m, z, ht, h0, r => by
    rw [tree] at r; split_ifs at r
    · exact tree_res h t rt m z (by omega) h0 r
    · obtain ⟨l, a, r⟩ := OP.runs_bind.mp r; obtain ⟨u, b, r⟩ := OP.runs_bind.mp r; cases r
      obtain ⟨e, e1, rfl, s, e2, e3, e4, -⟩ := cv_res (fun z => tree_res h t false _ z (by omega) nofun) a
      obtain ⟨e', f1, rfl, s', f2, f3, f4, -⟩ := cv_res (fun z => tree_res h _ false _ z (by omega) nofun) b
      obtain ⟨a, b, -⟩ := call_spec π k (le_refl 8) rt true false false (t := 0) (by decide) (fun _ => rfl) key (e.2.1 0).lo (e'.2.1 0).lo
      replace a : srt π (call key 0 64 (16 * k.toNat + 8 * rt.toNat + 4) (e.2.1 0).lo (e'.2.1 0).lo).ct = .par rt := a
      exact ⟨s ++ s', .join (by simp only [links, a]; rfl) (e4.trans (by simp only [links, a]; rfl)) (f4.trans (by simp only [links, a]; rfl)) e1 f1 e2 f2,
        by rw [words, List.flatMap_append]; exact (congrArg₂ _ e3 f3).trans (List.take_append_drop _ _), by simp only [a]; rfl, b⟩
theorem b3_res {B m d} (r : (b3 k key m).Runs (prim π B) d) : ResD π B true m d := cv_res (fun z => tree_res 32 0 true m z (by decide) fun _ => rfl) r
theorem ResD.inj {B rt m m' d} (hc : ¬ (sig π).Col B) (h : ResD π B rt m d) (h' : ResD π B rt m' d) : m = m' := by
  obtain ⟨e, a1, a2, s, a4, rfl, a3, -⟩ := h; obtain ⟨e', b1, b2, s', b4, rfl, b3, -⟩ := h'
  cases Sig.uniq hc a1 b1 (a3.trans b3.symm) (a2.trans b2.symm)
  rw [show s = s' from (links π).mode.uniq hc a4 b4]
end TowerProofs.BlakeCipher
