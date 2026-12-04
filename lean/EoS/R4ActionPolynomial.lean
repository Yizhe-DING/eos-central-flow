module

public import EoS.R4ActionIteration
public import EoS.R4ActionLocal

public section
namespace EoS.R4.Action

theorem polynomial_drift : PolynomialDriftStatement := polynomial_from_local polynomial_local

example : type_of% polynomial_drift = PolynomialDriftStatement := rfl
#print axioms polynomial_drift

end EoS.R4.Action
