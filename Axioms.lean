import VirtualEquiv

#print axioms VirtualEquiv.mainClaim
#print axioms VirtualEquiv.densityAnswerClaim
#print axioms VirtualEquiv.entryPointRuleIf
#print axioms VirtualEquiv.hasDirichletDensity_univ
#print axioms VirtualEquiv.hasDirichletDensity_empty

/-! The proved theorems have exactly the frozen statements. -/
example : VirtualEquiv.MainClaim := VirtualEquiv.mainClaim
example : VirtualEquiv.DensityAnswerClaim := VirtualEquiv.densityAnswerClaim
example : VirtualEquiv.EntryPointRuleIf := VirtualEquiv.entryPointRuleIf
