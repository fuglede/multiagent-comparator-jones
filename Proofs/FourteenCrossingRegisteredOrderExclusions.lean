import Proofs.FourteenCrossingRegisteredCyclicExclusions
import Proofs.FourteenCrossingSevenSymmetricExclusions
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier5522.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier5342.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier5432.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier4352.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier4343.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier3533.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Routes

/-! Register both cyclic and symmetric lowering certificates. -/

namespace Jones.FourteenCrossing

open AdjacentProjection

def fiveFrontierRoutes : List (List SymmetricCyclicRoute) := [
  FiveFrontier3254.routes, FiveFrontier4334.routes, FiveFrontier2453.routes,
  FiveFrontier5243.routes, FiveFrontier3344.routes, FiveFrontier5423.routes,
  FiveFrontier2543.routes, FiveFrontier5333.routes, FiveFrontier5522.routes,
  FiveFrontier5342.routes, FiveFrontier5432.routes, FiveFrontier4253.routes,
  FiveFrontier4352.routes, FiveFrontier4343.routes, FiveFrontier4532.routes, FiveFrontier3533.routes,
  FiveFrontier4433.routes,
  FiveFrontier4442.routes,
  FiveFrontier2552.routes,
  FiveFrontier3353.routes,
  FiveFrontier3443.routes,
  FiveFrontier3452.routes,
  FiveFrontier3542.routes
]

private theorem fiveFrontierRoutes_checked :
    fiveFrontierRoutes.flatten.all (SymmetricCyclicRoute.check 4) = true := by
  simp only [fiveFrontierRoutes, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil,
    FiveFrontier3254.routes_checked, FiveFrontier4334.routes_checked, FiveFrontier2453.routes_checked,
    FiveFrontier5243.routes_checked, FiveFrontier3344.routes_checked,
    FiveFrontier5423.routes_checked, FiveFrontier2543.routes_checked, FiveFrontier5333.routes_checked,
    FiveFrontier5522.routes_checked, FiveFrontier5342.routes_checked, FiveFrontier5432.routes_checked,
    FiveFrontier4253.routes_checked, FiveFrontier4352.routes_checked, FiveFrontier4343.routes_checked,
    FiveFrontier4532.routes_checked, FiveFrontier3533.routes_checked, FiveFrontier4433.routes_checked, FiveFrontier4442.routes_checked, FiveFrontier2552.routes_checked, FiveFrontier3353.routes_checked, FiveFrontier3443.routes_checked, FiveFrontier3452.routes_checked, FiveFrontier3542.routes_checked]
  rfl

def fiveFrontierOrderExclusions : List (List Nat) :=
  fiveFrontierRoutes.flatten.map SymmetricCyclicRoute.source

def registeredOrderExclusions (n : Nat) : List (List Nat) :=
  registeredCyclicExclusions n ++
    if n = 4 then fiveFrontierOrderExclusions else if n = 6 then SevenSymmetric.exclusions else []

theorem registeredCyclicExclusions_subset (n : Nat) :
    registeredCyclicExclusions n ⊆ registeredOrderExclusions n :=
  fun _ member => List.mem_append_left _ member

theorem fiveFrontierOrderExclusions_subset :
    fiveFrontierOrderExclusions ⊆ registeredOrderExclusions 4 :=
  fun _ member => List.mem_append_right _ member

theorem fiveFrontierRouteExclusions_subset {routes : List SymmetricCyclicRoute}
    (listed : routes ∈ fiveFrontierRoutes) :
    routes.map SymmetricCyclicRoute.source ⊆ registeredOrderExclusions 4 := by
  intro order member
  obtain ⟨route, fromBatch, rfl⟩ := List.mem_map.mp member
  exact fiveFrontierOrderExclusions_subset
    (List.mem_map_of_mem (List.mem_flatten.mpr ⟨routes, listed, fromBatch⟩))

theorem orderExclusion_contradicts_minimum (w : BraidWord n)
    (listed : unsigned w ∈ registeredOrderExclusions n) (least : IsLeastNormal w)
    (minimum : IsLeastDetectionOrder w) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : False := by
  rcases List.mem_append.mp listed with cyclic | symmetric
  · exact not_least_of_registeredCyclicExclusion w cyclic least
  by_cases width : n = 4
  · subst n
    have listed : unsigned w ∈ fiveFrontierOrderExclusions := by simpa using symmetric
    exact not_minimum_of_symmetricCyclicRoutes w listed fiveFrontierRoutes_checked knot unit minimum
  · by_cases seven : n = 6
    · subst n
      exact SevenSymmetric.not_minimum_of_exclusion w (by simpa using symmetric) knot unit minimum
    · simp [width, seven] at symmetric

end Jones.FourteenCrossing
