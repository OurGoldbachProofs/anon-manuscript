import AllGenusPrimeTwist.Community.UltrametricBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Axiom-cleanliness verification for the harvested ultrametric cluster-tree module
and its `AllGenusPrimeTwist.Cluster` bridges. -/

#print axioms Conjectures.Erdos.Ms24AllgenusUltrametricOddClusterSplittingAndEndpoints
#print axioms AllGenusPrimeTwist.Community.ultrametric_odd_cluster_orthogonal_splitting
#print axioms AllGenusPrimeTwist.Community.ultrametric_odd_val_endpoints_full_meet
#print axioms AllGenusPrimeTwist.Community.ultrametric_even_val_equation_one
