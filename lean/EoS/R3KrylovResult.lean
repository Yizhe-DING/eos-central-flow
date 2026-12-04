module

public import EoS.R3Krylov
public import EoS.R3KrylovBounds

public section
namespace EoS.R3.Krylov

theorem bounded_average : BoundedAverageStatement := bounded_of_conservation conservation

end EoS.R3.Krylov
