import SecretSBoxes.Attacks
import SecretSBoxes.Cipher
import SecretSBoxes.Cipher.Sanity
import SecretSBoxes.LowDegree
import SecretSBoxes.Mac
import SecretSBoxes.Mac.Sanity

/-! # Each statement, with its proof -/

namespace SecretSBoxes

-- `Mac`
example : MacGivesPublicKeys := mac_gives_public_keys
example : MacWorstCaseSuffices := mac_worst_case_suffices
example : TagIsASumOfProducts := tag_is_a_sum_of_products
example : SamplesDetermineTheSBox := samples_determine_the_sbox

-- `Cipher`
example : CipherGivesPublicKeys := cipher_gives_public_keys
example : CipherWorstCaseSuffices := cipher_worst_case_suffices
example : MiddleSBoxLinksTwoSums := middle_sbox_links_two_sums
example : LinkIsASumOfProducts := link_is_a_sum_of_products
example : CodebookRevealsAKey := codebook_reveals_a_key
example : ManyPlaintextsRevealAKey := many_plaintexts_reveal_a_key

-- `LowDegree`
example : LowDegreeTestsFail := low_degree_tests_fail

-- `Attacks`
example : ChosenMessagesRevealTheSBox := chosen_messages_reveal_the_sbox
example : ManySamplesRevealTheSBox := many_samples_reveal_the_sbox
example : GuessingRevealsTheSBox := guessing_reveals_the_sbox

end SecretSBoxes
