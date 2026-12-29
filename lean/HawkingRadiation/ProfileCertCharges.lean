import HawkingRadiation.ProfileCertCharge
import HawkingRadiation.ProfileCertHot
import HawkingRadiation.ProfileCertOuter
import HawkingRadiation.ProfileCertLeft
import HawkingRadiation.ProfileCertRight

/-! # Rational charged data for the four layer certificates -/

noncomputable section
namespace HawkingRadiation.ProfileCert

namespace Hot

def charges : ChargeData :=
  ⟨1322421367977821583173357780074849816449618383761/2^160, 0.9,
   1607629393688082295923695018676690394464575901473/2^160,
   146115147164939468517712515121419424683367572798/2^160⟩

theorem aligned : charges.Aligned plan := by
  constructor <;> norm_num [charges,plan,ends,parameters,Box.real,unit,D,S]

end Hot

namespace Outer

def charges : ChargeData :=
  ⟨1458581555111820869219568108280676196395520832402/2^160, 0.056,
   2819030750958106997239200960756912119211592518924/2^160,
   1067015694276826770746181626281790473997858342272/2^160⟩

theorem aligned : charges.Aligned plan := by
  constructor <;> norm_num [charges,plan,ends,parameters,Box.real,unit,D,S]

end Outer

namespace Left

def charges : ChargeData :=
  ⟨1461355494474434437049625603870553912231353942256/2^160, 0.05675,
   2838950217136195694006378753453046926922277343705/2^160,
   1362871502163290487431462406664095469553611154052/2^160⟩

theorem aligned : charges.Aligned plan := by
  constructor <;> norm_num [charges,plan,ends,parameters,Box.real,unit,D,S]

end Left

namespace Right

def charges : ChargeData :=
  ⟨1461355494474434437049625603870553912231353942256/2^160, 0.0568,
   2838877117392759456510476890518113730796105163342/2^160,
   1362798229788371573564902279740944493424308140265/2^160⟩

theorem aligned : charges.Aligned plan := by
  constructor <;> norm_num [charges,plan,ends,parameters,Box.real,unit,D,S]

end Right

end HawkingRadiation.ProfileCert
