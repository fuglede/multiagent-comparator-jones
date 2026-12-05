import Proofs.FiveStrandBlockAction
import Proofs.FiveStrandBigelowInsertion

/-!
# Nonzero integral powers of the Bigelow insertion

The five-dimensional block at bracket parameter two has an exact
order-five recurrence for either direction of the power. The signed
traces grow away from zero.
-/

namespace Jones.TL₅.BigelowPower

open Lean.Grind

private def growthWindow (f : Nat → Rat) (b : Rat) (n : Nat) : Prop :=
  0 ≤ f n ∧ b*f n ≤ f (n+1) ∧ b*f (n+1) ≤ f (n+2) ∧
    b*f (n+2) ≤ f (n+3) ∧ b*f (n+3) ≤ f (n+4)

private theorem monotone_of_growth (b x y : Rat) (big : 1 ≤ b) (nonneg : 0 ≤ x)
    (growth : b*x ≤ y) : x ≤ y := by
  have scale := Rat.mul_le_mul_of_nonneg_right big nonneg
  rw [Rat.one_mul] at scale
  exact Rat.le_trans scale growth

private theorem growth_term_lower (b x y c : Rat) (bpos : 0 ≤ b) (nonneg : 0 ≤ x)
    (growth : b*x ≤ y) (bound : -(b*b) ≤ c) : -(b*y) ≤ c*x := by
  have scale := Rat.mul_le_mul_of_nonneg_left growth bpos
  have low := Rat.mul_le_mul_of_nonneg_right bound nonneg
  grind only

/-- A dominant last coefficient propagates positive growth in an order-five
recurrence. The first four coefficients may have either sign. -/
theorem pos_of_dominant_orderFive_recurrence (f : Nat → Rat) (b c₀ c₁ c₂ c₃ c₄ : Rat)
    (big : 1 ≤ b) (last : 5*b ≤ c₄)
    (low₀ : -(b*b) ≤ c₀) (low₁ : -(b*b) ≤ c₁) (low₂ : -(b*b) ≤ c₂) (low₃ : -(b*b) ≤ c₃)
    (nonneg : 0 ≤ f 0) (first : 0 < f 1)
    (initial : ∀ i : Fin 4, b*f i.val ≤ f (i.val+1))
    (recurrence : ∀ n, f (n+5) =
      c₀*f n+c₁*f (n+1)+c₂*f (n+2)+c₃*f (n+3)+c₄*f (n+4)) :
    ∀ n, 0 < f (n+1) := by
  have bpos : 0 ≤ b := by grind
  have step (n : Nat) (window : growthWindow f b n) : growthWindow f b (n+1) := by
    obtain ⟨h0,g0,g1,g2,g3⟩ := window
    have m0 := monotone_of_growth _ _ _ big h0 g0
    have h1 := Rat.le_trans h0 m0
    have m1 := monotone_of_growth _ _ _ big h1 g1
    have h2 := Rat.le_trans h1 m1
    have m2 := monotone_of_growth _ _ _ big h2 g2
    have h3 := Rat.le_trans h2 m2
    have m3 := monotone_of_growth _ _ _ big h3 g3
    have h4 := Rat.le_trans h3 m3
    have dominates (i : Nat) (small : f i ≤ f (n+3)) : b*f i ≤ f (n+4) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left small bpos) g3
    have a0 := growth_term_lower _ _ _ _ bpos h0
      (dominates n (Rat.le_trans m0 (Rat.le_trans m1 m2))) low₀
    have a1 := growth_term_lower _ _ _ _ bpos h1
      (dominates (n+1) (Rat.le_trans m1 m2)) low₁
    have a2 := growth_term_lower _ _ _ _ bpos h2 (dominates (n+2) m2) low₂
    have a3 := growth_term_lower _ _ _ _ bpos h3 g3 low₃
    have a4 := Rat.mul_le_mul_of_nonneg_right last h4
    have g4 : b*f (n+4) ≤ f (n+5) := by
      rw [recurrence n]
      grind only
    exact ⟨h1,g1,g2,g3,g4⟩
  have window (n : Nat) : growthWindow f b n := by
    induction n with
    | zero => exact ⟨nonneg,initial 0,initial 1,initial 2,initial 3⟩
    | succ n ih => exact step n ih
  intro n
  induction n with
  | zero => exact first
  | succ n ih =>
    have next := (window n).2.2.1
    have mono := monotone_of_growth _ _ _ big (Rat.le_of_lt ih) next
    grind only


private abbrev Mat := Fin 5 → Fin 5 → Rat
private abbrev Dense := Array (Array Rat)

private def sum5 (f : Fin 5 → Rat) : Rat := f 0+f 1+f 2+f 3+f 4

private theorem sum5_eq (f : Fin 5 → Rat) : ((List.finRange 5).map f).sum = sum5 f := by
  rw [show List.finRange 5 = [0,1,2,3,4] by decide +kernel]
  simp [sum5, Rat.add_assoc, Rat.add_zero]

private def one : Mat := fun i j => if i = j then 1 else 0
private def mul (a b : Mat) : Mat := fun i j => sum5 fun k => a i k*b k j
private def scale (c : Rat) (m : Mat) : Mat := fun i j => c*m i j
private def addScaled (a : Mat) (c : Rat) (b : Mat) : Mat := fun i j => a i j+c*b i j
private def tr (m : Mat) : Rat := sum5 fun i => m i i

private theorem mul_assoc (a b c : Mat) : mul (mul a b) c = mul a (mul b c) := by
  funext i j
  simp only [mul, sum5]
  grind only

private theorem mul_one (a : Mat) : mul a one = a := by
  funext i j
  have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl <;> simp [mul, one, sum5] <;> grind

private theorem mul_scale (a b : Mat) (c : Rat) :
    mul a (scale c b) = scale c (mul a b) := by
  funext i j
  simp only [mul, scale, sum5]
  grind only

private theorem mul_scale_left (a b : Mat) (c : Rat) :
    mul (scale c a) b = scale c (mul a b) := by
  funext i j
  simp only [mul, scale, sum5]
  grind only

private theorem scale_mul (r s : Rat) (a : Mat) :
    scale r (scale s a) = scale (r*s) a := by
  funext i j
  simp [scale, Rat.mul_assoc]

private theorem trace_scale (c : Rat) (a : Mat) : tr (scale c a) = c*tr a := by
  simp only [tr, scale, sum5]
  grind only

private theorem trace_mul_addScaled (u v w : Mat) (c : Rat) :
    tr (mul u (addScaled v c w)) = tr (mul u v)+c*tr (mul u w) := by
  simp only [tr, mul, addScaled, sum5]
  grind only

private def power (a : Mat) : Nat → Mat
  | 0 => one
  | n+1 => mul (power a n) a

private theorem power_add (a : Mat) (n k : Nat) :
    power a (n+k) = mul (power a n) (power a k) := by
  induction k with
  | zero => rw [Nat.add_zero, power, mul_one]
  | succ k ih => rw [Nat.add_succ, power, power, ih, mul_assoc]

private theorem power_neg (a : Mat) (n : Nat) :
    power (scale (-1) a) n = scale ((-1 : Rat)^n) (power a n) := by
  induction n with
  | zero =>
    funext i j
    simp [power, scale, Rat.pow_zero, Rat.one_mul]
  | succ n ih =>
    rw [power, power, ih, mul_scale, mul_scale_left, scale_mul, Rat.pow_succ]
    congr 1
    exact Rat.mul_comm _ _

private def pack (m : Mat) : Dense :=
  Array.ofFn fun i : Fin 5 => Array.ofFn fun j : Fin 5 => m i j

private def unpack (m : Dense) : Mat := fun i j => (m[i.val]!)[j.val]!

private theorem lookup (u : Fin 5 → α) [Inhabited α] (i : Fin 5) :
    (Array.ofFn u)[i.val]! = u i := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem unpack_pack (m : Mat) : unpack (pack m) = m := by
  funext i j
  simp only [unpack, pack, lookup]

private def densePower (a : Dense) : Nat → Dense
  | 0 => pack one
  | n+1 => pack (mul (unpack (densePower a n)) (unpack a))

private theorem densePower_eq (a : Dense) (n : Nat) :
    unpack (densePower a n) = power (unpack a) n := by
  induction n with
  | zero => exact unpack_pack one
  | succ n ih => rw [densePower, unpack_pack, ih, power]

private def wordMatrix (w : BraidWord 4) : Mat :=
  unpack (block1WordMatrix (loopValue 2) (cupWeight 2) w)

private theorem wordMatrix_nil : wordMatrix [] = one := by
  have h : block1WordMatrix (loopValue 2) (cupWeight 2) [] = pack one := by decide +kernel
  rw [wordMatrix, h, unpack_pack]

private theorem wordMatrix_append (u v : BraidWord 4) :
    wordMatrix (u ++ v) = mul (wordMatrix u) (wordMatrix v) := by
  funext i j
  simp only [wordMatrix, unpack, mul]
  rw [← sum5_eq, block1WordMatrix_append]

private theorem wordMatrix_trace (w : BraidWord 4) :
    tr (wordMatrix w) = fiveBlockTrace 2 w := by
  rw [← fastFiveBlockTrace_eq]
  exact (sum5_eq _).symm

private def seed : Sign → BraidWord 4
  | .positive => bigelowWord
  | .negative => ArtinWord.inverseWord bigelowWord

private def positiveData : Dense :=
  #[#[(227066136482844880418492150503764059102121871644183187607508869989594202448276065909041 : Rat)/22300745198530623141535718272648361505980416,
    (-3682252585644390524928913471400765050254237751397932497909749286057084478969154625 : Rat)/89202980794122492566142873090593446023921664,
    (-14380069913455775908127897089163597471550224520967224169369406046280902358173375 : Rat)/332306998946228968225951765070086144,
    (233196609722582549376089538133769195450570025692529916801372734154890867375 : Rat)/1329227995784915872903807060280344576,
    (-215757235314219872714067704445184465660619529152372948384242614160910521329063375 : Rat)/85070591730234615865843651857942052864],
  #[(227065920782190514878205492658717914383942239219939435079761982851409927340209267842625 : Rat)/89202980794122492566142873090593446023921664,
    (-3682249087701876658686531388317350450986496557816802894420796195050050857238757969 : Rat)/356811923176489970264571492362373784095686656,
    (-14380056253160417912405174382593892094347009150719179038730923262482751593267375 : Rat)/1329227995784915872903807060280344576,
    (233196388198307322247074346953605698264469874928660180494383573375233641375 : Rat)/5316911983139663491615228241121378304,
    (-215757030356415233742023816124436904769195145295724411607349251513453986697437375 : Rat)/340282366920938463463374607431768211456],
  #[(14191405302226084912163396239576906539190545524636711482306103766956977338878729085375 : Rat)/348449143727040986586495598010130648530944,
    (-230137085509435017653888059557153036846266166189650228852883029761832613327699375 : Rat)/1393796574908163946345982392040522594123776,
    (-898739915943459437594745042075604475978464799137246564479761443243156246216529 : Rat)/5192296858534827628530496329220096,
    (14574553717869036747589172760659625439826316640136799028741106588078486625 : Rat)/20769187434139310514121985316880384,
    (-13484610345951744751766004869682319557913924544146394760245595859076498075426625 : Rat)/1329227995784915872903807060280344576],
  #[(14191620052382186110336935571951837753472269102405523641897918429809065227522300797375 : Rat)/1393796574908163946345982392040522594123776,
    (-230140568038049014292954255902736975341883389043662734096940272454230325031763375 : Rat)/5575186299632655785383929568162090376495104,
    (-898753516043881695329927168116957966430258932969951214419594531796178314444625 : Rat)/20769187434139310514121985316880384,
    (14574774265983854292474223449092706504496859195217612403375033628520920161 : Rat)/83076749736557242056487941267521536,
    (-13484814400597150638815430404216514728242965515401829552621467436595593670434625 : Rat)/5316911983139663491615228241121378304],
  #[(15015815887576371789406952293366409777366959243312609511818370051099095138775407485375 : Rat)/348449143727040986586495598010130648530944,
    (-243506265328848773489651860148758280249934075032414480697204448270704665572179375 : Rat)/1393796574908163946345982392040522594123776,
    (-950949734802229649058787500272019151119228493997133870332383202166229394636625 : Rat)/5192296858534827628530496329220096,
    (15421222254626482212996189077547855600364052905620115124433404120289686625 : Rat)/20769187434139310514121985316880384,
    (-14267961625953789782230129533751006025736612992568231716600958736472776649482049 : Rat)/1329227995784915872903807060280344576]]

private def inverseData : Dense :=
  #[#[(955112611644914427550709734832647647110155368432051396558384795027174347246401 : Rat)/1393796574908163946345982392040522594123776,
    (-245352012269036698754661815293394279393702627007311456333470805134057880413346625 : Rat)/348449143727040986586495598010130648530944,
    (11784295297492980271874139134977304650354584029631290405948144154015933375 : Rat)/5575186299632655785383929568162090376495104,
    (244396886969307376861946700145803514031287486868127803152249825089183170501282625 : Rat)/1393796574908163946345982392040522594123776,
    (-60044952809505642105626798368193395035086276919117274007290878190796625 : Rat)/5575186299632655785383929568162090376495104],
  #[(62549610606972516523703616172153676200831434090722887072848749508460018413242648625 : Rat)/348449143727040986586495598010130648530944,
    (-16067919784490161882010878017217917136844923610379850621336883717552020104337432483889 : Rat)/87112285931760246646623899502532662132736,
    (771744685546827090308269051556398252007593209809409896367983511099830711367375 : Rat)/1393796574908163946345982392040522594123776,
    (16005369342950030951337762931003668194477597796724539522337241315340385452810078488625 : Rat)/348449143727040986586495598010130648530944,
    (-3932299051815810160367375831370967822368208388628861350217294005653322402625 : Rat)/1393796574908163946345982392040522594123776],
  #[(14382873294217673551545463020251657684993486626635496185201116968155796156034625 : Rat)/89202980794122492566142873090593446023921664,
    (-3694712918583923141875775166161856071704471247431875239487604161948684650936450625 : Rat)/22300745198530623141535718272648361505980416,
    (177457635946806392852439702287663791016657859619077818627008333829951652031 : Rat)/356811923176489970264571492362373784095686656,
    (3680329854222067836966316676938519421363912246139443995892673380618786315513474625 : Rat)/89202980794122492566142873090593446023921664,
    (-904206412612494974514861840449380562215955171868345146366287092823724625 : Rat)/356811923176489970264571492362373784095686656],
  #[(941923607179583290435955225629381722013274520014142625859677980247730070361610882625 : Rat)/22300745198530623141535718272648361505980416,
    (-241963983730892610330168985874392217511266127319627961771242373177961658644739449986625 : Rat)/5575186299632655785383929568162090376495104,
    (11621567760022298488754675346474472308248204013257778439657359528998050896093375 : Rat)/89202980794122492566142873090593446023921664,
    (241022047610836443099281030779963833210334088540108491815470185813013656726294204223041 : Rat)/22300745198530623141535718272648361505980416,
    (-59215801208877867197769915073578283321910123313572453748755634249486590636625 : Rat)/89202980794122492566142873090593446023921664],
  #[(124965326798652736279674287439174464234275741684373778735082538455874625 : Rat)/5575186299632655785383929568162090376495104,
    (-32101444395235290424778054267953305326372655170591194624533726869429570625 : Rat)/1393796574908163946345982392040522594123776,
    (1541837365563141675062845185131387743300542234196418660210384925375 : Rat)/22300745198530623141535718272648361505980416,
    (31976477408349025915932287524781495158934676979239802895255175391662914625 : Rat)/5575186299632655785383929568162090376495104,
    (-7856180579090690422111130100836868539514634601424589891383984209 : Rat)/22300745198530623141535718272648361505980416]]

private def betaData : Sign → Dense
  | .positive => positiveData
  | .negative => inverseData

private def baseData : Dense :=
  #[#[0, 0, 0, (-1 : Rat)/256, 0], #[0, 0, 0, 0, (-1 : Rat)/256], #[0, (-1 : Rat)/256, 0, 0, 0],
  #[(1 : Rat)/16, (-1 : Rat)/64, 0, 0, (-1 : Rat)/64], #[0, 0, (1 : Rat)/16, (-1 : Rat)/64, 0]]

private def coefficients : Array Rat :=
  #[-1,
  (61957846430989313940394145305559888155338130145564954689380208371473344097893215483457345 : Rat)/356811923176489970264571492362373784095686656,
  (-512754072727918566349504495857542797887555005113856588419536439804394007491782727440681261515640656201546011781991404385 : Rat)/1606938044258990275541962092341162602522202993782792835301376,
  (-512754072727918566349504495857542797887555005113856588419536439804394007491782727440681261515640656201546011781991404385 : Rat)/1606938044258990275541962092341162602522202993782792835301376,
  (61957846430989313940394145305559888155338130145564954689380208371473344097893215483457345 : Rat)/356811923176489970264571492362373784095686656]

set_option maxHeartbeats 2000000 in
private theorem betaMatrix_eq (d : Sign) :
    block1WordMatrix (loopValue 2) (cupWeight 2) (seed d) = betaData d := by
  cases d <;> decide +kernel

private theorem baseMatrix_eq :
    block1WordMatrix (loopValue 2) (cupWeight 2) fiveStrandUnknotWord = baseData := by
  decide +kernel

private def negBeta (d : Sign) : Dense := pack (scale (-1) (unpack (betaData d)))
private def nmat (d : Sign) : Mat := unpack (negBeta d)
private def amat : Mat := unpack baseData

private def recurrenceRhs (a : Dense) : Mat :=
  addScaled (addScaled (addScaled (addScaled (scale coefficients[0]! one)
    coefficients[1]! (unpack (densePower a 1)))
    coefficients[2]! (unpack (densePower a 2)))
    coefficients[3]! (unpack (densePower a 3)))
    coefficients[4]! (unpack (densePower a 4))

set_option maxHeartbeats 1800000 in
private theorem checkedMatrixRecurrence (d : Sign) :
    densePower (negBeta d) 5 = pack (recurrenceRhs (negBeta d)) := by
  cases d <;> decide +kernel

private theorem matrixRecurrence (d : Sign) :
    power (nmat d) 5 = addScaled (addScaled (addScaled (addScaled (scale coefficients[0]! one)
      coefficients[1]! (power (nmat d) 1)) coefficients[2]! (power (nmat d) 2))
      coefficients[3]! (power (nmat d) 3)) coefficients[4]! (power (nmat d) 4) := by
  have h := congrArg unpack (checkedMatrixRecurrence d)
  simpa only [densePower_eq, unpack_pack, recurrenceRhs, nmat] using h

private def values (d : Sign) (k : Nat) : Rat := tr (mul amat (power (nmat d) k))

private theorem values_rec (d : Sign) (k : Nat) :
    values d (k+5) = coefficients[0]!*values d k + coefficients[1]!*values d (k+1) +
      coefficients[2]!*values d (k+2) + coefficients[3]!*values d (k+3) +
      coefficients[4]!*values d (k+4) := by
  unfold values
  rw [power_add, ← mul_assoc, matrixRecurrence]
  simp only [trace_mul_addScaled, mul_scale, trace_scale, mul_one]
  simp only [mul_assoc, ← power_add]

private def denseValues (d : Sign) (k : Nat) : Rat :=
  tr (mul amat (unpack (densePower (negBeta d) k)))

private theorem denseValues_eq (d : Sign) (k : Nat) : denseValues d k = values d k := by
  simp only [denseValues, values, nmat, densePower_eq]

private theorem values_pos (d : Sign) (n : Nat) : 0 < values d (n+1) := by
  let bound : Rat := 2^(100 : Nat)
  have last : 5*bound ≤ coefficients[4]! := by decide +kernel
  have lower₀ : -(bound*bound) ≤ coefficients[0]! := by decide +kernel
  have lower₁ : -(bound*bound) ≤ coefficients[1]! := by decide +kernel
  have lower₂ : -(bound*bound) ≤ coefficients[2]! := by decide +kernel
  have lower₃ : -(bound*bound) ≤ coefficients[3]! := by decide +kernel
  have zero : 0 ≤ denseValues d 0 := by cases d <;> decide +kernel
  have first : 0 < denseValues d 1 := by cases d <;> decide +kernel
  have starts (i : Fin 4) : bound*denseValues d i.val ≤ denseValues d (i.val+1) := by
    cases d <;> rcases fin_four i with rfl | rfl | rfl | rfl <;> decide +kernel
  simp only [denseValues_eq] at zero first starts
  exact pos_of_dominant_orderFive_recurrence (values d) bound _ _ _ _ _
    (by decide +kernel) last lower₀ lower₁ lower₂ lower₃ zero first starts (values_rec d) n

private def wordPower (d : Sign) : Nat → BraidWord 4
  | 0 => []
  | n+1 => wordPower d n ++ seed d

/-- The standard five-strand unknot followed by a power of Bigelow's
commutator or its inverse. -/
def signedInsertion (d : Sign) (n : Nat) : BraidWord 4 := fiveStrandUnknotWord ++ wordPower d n

/-- The standard five-strand unknot followed by a nonnegative power of
Bigelow's commutator. -/
def insertion (n : Nat) : BraidWord 4 := signedInsertion .positive n

/-- The standard five-strand unknot followed by an integral power of
Bigelow's commutator. -/
def exponentInsertion (k : Int) : BraidWord 4 :=
  signedInsertion (if k < 0 then .negative else .positive) k.natAbs

private theorem follow_outside (indices : List (Fin 4)) (k : Nat) (outside : 5 ≤ k) :
    ClosurePermutation.follow indices k = k := by
  induction indices generalizing k with
  | nil => rfl
  | cons i indices ih =>
    have hi := i.isLt
    have swap : ClosurePermutation.swap i.val k = k := by
      simp [ClosurePermutation.swap, show k ≠ i.val by omega, show k ≠ i.val+1 by omega]
    change ClosurePermutation.follow indices (ClosurePermutation.swap i.val k) = k
    rw [swap, ih k outside]

private theorem seed_follow (d : Sign) (k : Nat) :
    ClosurePermutation.follow ((seed d).map Crossing.index) k = k := by
  by_cases inside : k < 5
  · have values : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    cases d <;> rcases values with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · exact follow_outside _ _ (by omega)

private theorem power_follow (d : Sign) (n k : Nat) :
    ClosurePermutation.follow ((wordPower d n).map Crossing.index) k = k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [wordPower, List.map_append, ClosurePermutation.follow, List.foldl_append]
    change ClosurePermutation.follow ((seed d).map Crossing.index)
      (ClosurePermutation.follow ((wordPower d n).map Crossing.index) k) = k
    rw [seed_follow, ih]

/-- Every power insertion has a one-component closure. -/
theorem signedInsertion_isKnot (d : Sign) (n : Nat) : IsKnot ⟨4,signedInsertion d n⟩ := by
  have same (k : Nat) :
      ClosurePermutation.follow ((signedInsertion d n).map Crossing.index) k =
        ClosurePermutation.follow (fiveStrandUnknotWord.map Crossing.index) k := by
    rw [signedInsertion, List.map_append, ClosurePermutation.follow, List.foldl_append]
    exact power_follow d n _
  change componentCount ((signedInsertion d n).map fun c => (c.index, .crossed)) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount, ClosurePermutation.cycleCount_eq_of_follow_eq same]
  decide +kernel

/-- Every nonnegative power insertion has a one-component closure. -/
theorem insertion_isKnot (n : Nat) : IsKnot ⟨4,insertion n⟩ :=
  signedInsertion_isKnot .positive n

/-- Every integral power insertion has a one-component closure. -/
theorem exponentInsertion_isKnot (k : Int) : IsKnot ⟨4,exponentInsertion k⟩ :=
  signedInsertion_isKnot _ _

private theorem wordMatrix_wordPower (d : Sign) (n : Nat) :
    wordMatrix (wordPower d n) = power (wordMatrix (seed d)) n := by
  induction n with
  | zero => exact wordMatrix_nil
  | succ n ih => rw [wordPower, wordMatrix_append, ih, power]

private theorem values_trace (d : Sign) (n : Nat) :
    values d n = (-1 : Rat)^n*fiveBlockTrace 2 (signedInsertion d n) := by
  have beta : unpack (betaData d) = wordMatrix (seed d) :=
    congrArg unpack (betaMatrix_eq d).symm
  have base : amat = wordMatrix fiveStrandUnknotWord :=
    congrArg unpack baseMatrix_eq.symm
  rw [values, nmat, negBeta, unpack_pack, beta, base, power_neg, mul_scale, trace_scale,
    ← wordMatrix_wordPower, ← wordMatrix_append, wordMatrix_trace, signedInsertion]

private theorem burau_append (t ti : Rat) (u v : BraidWord 4) (x : Column4 Rat) :
    burauWord4 t ti (u ++ v) x = burauWord4 t ti u (burauWord4 t ti v x) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, burauWord4, ih]

private theorem burauGenerator_inverse (t : Rat) (ht : t ≠ 0) (c : Crossing 4)
    (u : Column4 Rat) :
    burauGenerator4 t t⁻¹ ⟨c.index,c.sign.flip⟩ (burauGenerator4 t t⁻¹ c u) = u := by
  have inv : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  obtain ⟨index,sign⟩ := c
  funext j
  rcases fin_four index with rfl | rfl | rfl | rfl <;>
    rcases fin_four j with rfl | rfl | rfl | rfl <;> cases sign <;>
    simp [burauGenerator4, Sign.flip] <;> grind

private theorem burau_inverse_left (t : Rat) (ht : t ≠ 0) (w : BraidWord 4)
    (u : Column4 Rat) :
    burauWord4 t t⁻¹ (ArtinWord.inverseWord w) (burauWord4 t t⁻¹ w u) = u := by
  induction w generalizing u with
  | nil => rfl
  | cons c w ih =>
    rw [ArtinWord.inverseWord, burau_append]
    simp only [burauWord4, burauGenerator_inverse t ht]
    exact ih u

private theorem burau_seed (t : Rat) (ht : t ≠ 0) (d : Sign) (i : Fin 4) :
    burauWord4 t t⁻¹ (seed d) (supported i 1) = supported i 1 := by
  cases d with
  | positive => exact bigelowWord_reducedBurau_identity t ht i
  | negative =>
    have h := burau_inverse_left t ht bigelowWord (supported i 1)
    rw [bigelowWord_reducedBurau_identity t ht] at h
    exact h

private theorem burau_wordPower (t : Rat) (ht : t ≠ 0) (d : Sign) (n : Nat) (i : Fin 4) :
    burauWord4 t t⁻¹ (wordPower d n) (supported i 1) = supported i 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordPower, burau_append, burau_seed t ht, ih]

private theorem writhe_append (u v : BraidWord 4) : writhe (u ++ v) = writhe u + writhe v := by
  simp [writhe, List.map_append, List.sum_append]

private theorem seed_writhe (d : Sign) : writhe (seed d) = 0 := by
  cases d <;> decide +kernel

private theorem writhe_wordPower (d : Sign) (n : Nat) : writhe (wordPower d n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordPower, writhe_append, ih, seed_writhe d, Int.add_zero]

private theorem trace_zero_of_unit (d : Sign) (n : Nat) (unit : jonesCoefficient ⟨4,signedInsertion d n⟩ = oneCoefficient) :
    fiveBlockTrace 2 (signedInsertion d n) = 0 := by
  have sameWrithe : writhe (signedInsertion d n) = writhe fiveStrandUnknotWord := by
    rw [signedInsertion, writhe_append, writhe_wordPower, Int.add_zero]
  have sameParity : parity (signedInsertion d n) = parity fiveStrandUnknotWord := by simp [parity, sameWrithe]
  have inverse : ((2 : Rat)^(-4 : Int))⁻¹ = (2 : Rat)^(4 : Int) := by decide +kernel
  have row (i : Fin 4) :
      burauWord4 ((2 : Rat)^(-4 : Int)) ((2 : Rat)^(4 : Int)) (signedInsertion d n) (supported i 1) =
        burauWord4 ((2 : Rat)^(-4 : Int)) ((2 : Rat)^(4 : Int)) fiveStrandUnknotWord (supported i 1) := by
    rw [signedInsertion, burau_append, ← inverse, burau_wordPower _ (by decide +kernel)]
  have sameTrace : standardBurauTrace4 ((2 : Rat)^(-4 : Int)) ((2 : Rat)^(4 : Int)) (signedInsertion d n) =
      standardBurauTrace4 ((2 : Rat)^(-4 : Int)) ((2 : Rat)^(4 : Int)) fiveStrandUnknotWord := by
    simp only [standardBurauTrace4, row]
  have traceBase : fiveBlockTrace 2 fiveStrandUnknotWord = 0 := by
    rw [← fastFiveBlockTrace_eq]
    decide +kernel
  have constraint := unitJones_trace_constraint 2 (by decide) (signedInsertion d n) unit
  have start := unitJones_trace_constraint 2 (by decide) fiveStrandUnknotWord
    fiveStrandUnknotWord_unitJones
  rw [sameWrithe, sameParity, sameTrace] at constraint
  rw [traceBase] at start
  let factor := (parity fiveStrandUnknotWord : Rat) * (2 : Rat)^(-2*writhe fiveStrandUnknotWord)
  have factor_ne : factor * U₁ (loopValue 2) ≠ 0 := by decide +kernel
  change loopValue 2 = factor *
    (U₅ (loopValue 2)+U₃ (loopValue 2)*standardBurauTrace4 _ _ fiveStrandUnknotWord+
      U₁ (loopValue 2)*fiveBlockTrace 2 (signedInsertion d n)) at constraint
  change loopValue 2 = factor *
    (U₅ (loopValue 2)+U₃ (loopValue 2)*standardBurauTrace4 _ _ fiveStrandUnknotWord+
      U₁ (loopValue 2)*0) at start
  grind only

/-- Every positive power of Bigelow's commutator or its inverse changes
the Jones polynomial of the standard five-strand unknot. -/
theorem signedInsertion_nonunit (d : Sign) (n : Nat) :
    jonesCoefficient ⟨4,signedInsertion d (n+1)⟩ ≠ oneCoefficient := by
  intro unit
  have positive := values_pos d n
  rw [values_trace, trace_zero_of_unit _ _ unit, Rat.mul_zero] at positive
  exact (by decide : ¬ (0 : Rat) < 0) positive

/-- Every positive power of Bigelow's commutator changes the Jones
polynomial of the standard five-strand unknot. -/
theorem insertion_nonunit (n : Nat) :
    jonesCoefficient ⟨4,insertion (n+1)⟩ ≠ oneCoefficient :=
  signedInsertion_nonunit .positive n

/-- Every nonzero integral power of Bigelow's commutator changes the
Jones polynomial of the standard five-strand unknot. -/
theorem exponentInsertion_nonunit (k : Int) (nonzero : k ≠ 0) :
    jonesCoefficient ⟨4,exponentInsertion k⟩ ≠ oneCoefficient := by
  have positive : 0 < k.natAbs := Int.natAbs_pos.mpr nonzero
  obtain ⟨n, magnitude⟩ : ∃ n : Nat, k.natAbs = n+1 :=
    ⟨k.natAbs-1, by omega⟩
  rw [exponentInsertion, magnitude]
  exact signedInsertion_nonunit _ n

/-- The zero exponent is the unique unit-Jones member of the integral
power family. -/
theorem exponentInsertion_unit_iff (k : Int) :
    jonesCoefficient ⟨4,exponentInsertion k⟩ = oneCoefficient ↔ k = 0 := by
  constructor
  · intro unit
    by_cases zero : k = 0
    · exact zero
    · exact False.elim (exponentInsertion_nonunit k zero unit)
  · rintro rfl
    exact fiveStrandUnknotWord_unitJones

end Jones.TL₅.BigelowPower
