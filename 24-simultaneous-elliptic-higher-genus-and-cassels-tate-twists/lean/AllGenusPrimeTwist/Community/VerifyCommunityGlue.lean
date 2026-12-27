import AllGenusPrimeTwist.Community.GlueAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Axiom-cleanliness verification across all 7 harvested community literature lemmas
and every bridged theorem in `AllGenusPrimeTwist.Community`. -/

-- 6 Non-Colliding Harvested Community Literature Theorems (7th verified in VerifyUltrametricGlue)
#print axioms Conjectures.Erdos.Ms24AllgenusGrenieMolteniMultiquadraticChebotarev
#print axioms Conjectures.Erdos.Ms24AllgenusQuadraticCharacterOrthogonalityAndPsiToPi
#print axioms Conjectures.Erdos.Ms24AllgenusSchaeferDescentAndRealLagrangianImages
#print axioms Conjectures.Erdos.Ms24AllgenusPadicHilbertSymbolAndTateDuality
#print axioms Conjectures.Erdos.Ms24AllgenusPoonenStollAlternatingParityAndRootNumber
#print axioms Conjectures.Erdos.Ms24AllgenusStarInertiaSimplicityAndG2Polarization

-- Bridge 1: Grenié–Molteni Cor. 1.2 → Window.Chebotarev & X = ⌊N^η⌋ short window
#print axioms AllGenusPrimeTwist.Community.tag_density_eq_inv_degree
#print axioms AllGenusPrimeTwist.Community.multiquadratic_conductor_average_lt_log_eight_N
#print axioms AllGenusPrimeTwist.Community.chebotarev_of_grenie_molteni
#print axioms AllGenusPrimeTwist.Community.short_window_eta_cutoff
#print axioms AllGenusPrimeTwist.Community.all_genus_prime_twist_short_window_eta
#print axioms AllGenusPrimeTwist.Community.nested_prime_twist_short_window_eta

-- Bridge 2: Real Dirichlet character orthogonality, ψ − θ stripping & Abel summation
#print axioms AllGenusPrimeTwist.Community.primes_card_character_expansion
#print axioms AllGenusPrimeTwist.Community.prime_power_strip_bound
#print axioms AllGenusPrimeTwist.Community.primes_abel_identity
#print axioms AllGenusPrimeTwist.Community.chebotarev_of_theta_error

-- Bridge 3: Poonen–Stoll alternating Cassels–Tate parity & Eq. (10) root number
#print axioms AllGenusPrimeTwist.Community.even_two_rank_of_alternating_pairing
#print axioms AllGenusPrimeTwist.Community.rank_one_of_alternating_sha
#print axioms AllGenusPrimeTwist.Community.all_genus_prime_twist_of_alternating_sha
#print axioms AllGenusPrimeTwist.Community.marked_family_of_alternating_sha
#print axioms AllGenusPrimeTwist.Community.gauss_sum_root_factor
#print axioms AllGenusPrimeTwist.Community.root_number_reverseSign_flip

-- Bridge 4: Actual ℝ/ℚ_[2]/ℚ_[p] Hilbert symbols, Schaefer/real Lagrangians & inertia
#print axioms AllGenusPrimeTwist.Community.symbols_hilbert_eq_conic_isotropy
#print axioms AllGenusPrimeTwist.Community.conic_isotropy_product_formula
#print axioms AllGenusPrimeTwist.Community.schaefer_real_complementary_lagrangians
#print axioms AllGenusPrimeTwist.Community.star_inertia_commutant_scalar
#print axioms AllGenusPrimeTwist.Community.congruence_subgroup_mod_four_torsion_free
#print axioms AllGenusPrimeTwist.Community.genus2_principal_polarization_splitting

-- Unified Flagship Community Closures
#print axioms AllGenusPrimeTwist.Community.all_genus_prime_twist_community_closed
#print axioms AllGenusPrimeTwist.Community.nested_prime_twist_community_closed
