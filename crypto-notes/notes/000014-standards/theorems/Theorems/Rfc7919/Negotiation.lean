import Standards.Rfc7919

/-! Sections 2 to 7: codepoints, the checks of client and server, and exponents. -/
namespace Standards.Rfc7919

/-- 2: the high byte is 0x01. -/
theorem isFFDHE_iff (c : Nat) : isFFDHE c ↔ c / 256 = 0x01 := by simp [isFFDHE]; omega

/-- 2, 7. -/
theorem codepoints : groups.map (·.value) = [256, 257, 258, 259, 260] ∧
    (∀ G ∈ groups, isFFDHE G.value ∧ ¬isPrivateUse G.value) ∧ ∀ c, isPrivateUse c → isFFDHE c :=
  ⟨by decide, by decide, by simp [isPrivateUse, isFFDHE]; omega⟩

/-- 3, 3.1: what holds if the client continues. -/
theorem client_eq_continue_iff (offered signature policy p g Y) : client offered signature policy p g Y = .continue ↔
    signature ∧ ((∃ G ∈ offered, G.p.toNat = p ∧ G.g = g) ∨ 2 ^ 767 ≤ p ∧ policy p g) ∧ 1 < Y ∧ Y < p - 1 := by
  rw [client, allowedSize, validate, show 768 - 1 = 767 from rfl]
  generalize 2 ^ 767 = b
  grind

/-- 4: toward a compatible client, a server selects only a group that was offered. -/
theorem selectable_iff {extension : List Nat} {c} (h : c ∈ extension ∧ isFFDHE c) (suite selected) :
    selectable extension suite selected ↔ suite ∧ ∃ G, selected = some G ∧ G.value ∈ extension := by
  cases selected <;> simp [selectable] <;> grind

/-- 4: the server goes on if the client is not compatible or offers something that is acceptable. -/
theorem onClientHello_eq_continue_iff (extension acceptable other) : onClientHello extension acceptable other = .continue ↔
    (∀ c ∈ extension, ¬isFFDHE c) ∨ (∃ c ∈ extension, isFFDHE c ∧ acceptable c) ∨ other := by
  simp [onClientHello]; grind

/-- 4: where the server would have to end the connection without a non-FFDHE cipher suite, it can select no FFDHE
group that it accepts. -/
theorem not_selectable {extension acceptable} (h : onClientHello extension acceptable false ≠ .continue) (suite)
    {selected : Option Group} (hG : ∀ G ∈ selected, isFFDHE G.value ∧ acceptable G.value) :
    ¬selectable extension suite selected := by
  rw [Ne, onClientHello_eq_continue_iff] at h
  cases selected <;> simp [selectable] <;> grind

theorem onClientKeyExchange_eq_continue_iff (p Y) : onClientKeyExchange p Y = .continue ↔ 1 < Y ∧ Y < p - 1 := by
  simp [onClientKeyExchange, validate]; omega

/-- 5.2: short exponents have at least twice as many bits as the strength. Those with fewer bits than `p` lie in the
traditional range. -/
theorem short_traditional : ∀ G ∈ groups, 2 * G.strength ≤ G.least ∧
    ∀ m h x, m < G.b → short G m x h → traditional G.p.toNat x := by
  have : ∀ G ∈ groups, 2 * G.strength ≤ G.least ∧ 2 ≤ G.least ∧ 2 ^ (G.b - 1) ≤ G.p.toNat - 2 := by decide +kernel
  intro G h
  have := this G h
  simp only [short, traditional, decide_eq_true_eq]
  refine ⟨this.1, fun m _ x _ => ?_⟩
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ m - 1 by omega)
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show m ≤ G.b - 1 by omega)
  omega

set_option exponentiation.threshold 276 in
/-- 5.2: the range of the example holds integers of 275 bits and one of 276 bits. -/
theorem short_example (x : Nat) : 2 ^ 274 ≤ x ∧ x ≤ 2 ^ 275 ↔
    short ffdhe3072 275 x (by decide) ∨ x = 2 ^ 275 ∧ short ffdhe3072 276 x (by decide) := by
  simp only [short, decide_eq_true_eq]
  omega

/-- 6.1: the choice is one that the client offered, and its cipher suite fits its group. -/
theorem preferred_eq_some {Suite : Type} {ffdhe : Suite → Bool} {suites extension supported s c}
    (h : preferred ffdhe suites extension supported = some (s, c)) :
    s ∈ suites ∧ c ∈ extension ∧ supported c ∧ ffdhe s = isFFDHE c := by
  obtain ⟨c, hc, e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s, e, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  simpa [List.mem_of_find?_eq_some e, List.mem_filter.1 hc] using List.find?_some e

/-- 6.1: the three examples, for any two codepoints of curves. The cipher suite with DHE is `true`. -/
theorem preferred_examples {secp256r1 secp384r1 : Nat} (h : ¬isFFDHE secp256r1 ∧ ¬isFFDHE secp384r1) :
    preferred id [true, false] [secp256r1, 257] (fun _ => true) = some (false, secp256r1) ∧
    preferred id [true, false] [260, secp384r1, 257, secp256r1] (fun _ => true) = some (true, 260) ∧
    preferred id [true, false] [260, secp384r1, 257, secp256r1] (· ∈ [secp384r1, 257]) = some (false, secp384r1) := by
  have : 260 ≠ secp384r1 := by rintro rfl; exact h.2 rfl
  simp [preferred, h, this, show isFFDHE 260 from rfl]

end Standards.Rfc7919
