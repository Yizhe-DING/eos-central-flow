module

public import EoS.R4ColdLocal
public section
namespace EoS.R4

theorem tracking : TrackingStatement := tracking_of_coldLocal Cold.cold_local

example : type_of% tracking = TrackingStatement := rfl
example : type_of% Cold.cold_local = ColdLocalStatement := rfl
#print axioms Cold.cold_local
#print axioms tracking

end EoS.R4
