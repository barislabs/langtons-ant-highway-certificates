import Jobs.M7.T0.Prefix
import Jobs.M7.T0.Part0
import Jobs.M7.T0.Part1
import Jobs.M7.T0.Part2
import Jobs.M7.T0.Part3
import Jobs.M7.T0.Part4
import Jobs.M7.T0.Part5
import Jobs.M7.T0.Part6
import Jobs.M7.T0.Part7
import Jobs.M7.T0.Part8
import Jobs.M7.T0.Part9
import Jobs.M7.T0.Part10
import Jobs.M7.T0.Part11
import Jobs.M7.T0.Part12
import Jobs.M7.T0.Part13
import Jobs.M7.T0.Part14
import Jobs.M7.T0.Part15
import Jobs.M7.T0.Part16
import Jobs.M7.T0.Part17
import Jobs.M7.T0.Part18
import Jobs.M7.T0.Part19
import Jobs.M7.T0.Part20
import Jobs.M7.T0.Part21
import Jobs.M7.T0.Part22
import Jobs.M7.T0.Part23
import Jobs.M7.T0.Part24
import Jobs.M7.T0.Part25
import Jobs.M7.T0.Part26

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

theorem branches : ∀ k q, (k,q) ∈ solved →
    Branch (Langton.run checkpoint.state k) q :=
  History.branchesCons C0.solvedBranch (
    History.branchesCons C1.solvedBranch (
    History.branchesCons C2.solvedBranch (
    History.branchesCons C3.solvedBranch (
    History.branchesCons C5.solvedBranch (
    History.branchesCons C6.solvedBranch (
    History.branchesCons C7.solvedBranch (
    History.branchesCons C10.solvedBranch (
    History.branchesCons C11.solvedBranch (
    History.branchesCons C12.solvedBranch (
    History.branchesCons C20.solvedBranch (
    History.branchesCons C21.solvedBranch (
    History.branchesCons C22.solvedBranch (
    History.branchesCons C25.solvedBranch (
    History.branchesCons C26.solvedBranch (
    History.branchesCons C27.solvedBranch (
    History.branchesCons C35.solvedBranch (
    History.branchesCons C36.solvedBranch (
    History.branchesCons C37.solvedBranch (
    History.branchesCons C40.solvedBranch (
    History.branchesCons C41.solvedBranch (
    History.branchesCons C42.solvedBranch (
    History.branchesCons C54.solvedBranch (
    History.branchesCons C55.solvedBranch (
    History.branchesCons C56.solvedBranch (
    History.branchesCons C64.solvedBranch (
    History.branchesCons C65.solvedBranch (
    History.branchesCons C66.solvedBranch (
    History.branchesCons C69.solvedBranch (
    History.branchesCons C70.solvedBranch (
    History.branchesCons C71.solvedBranch (
    History.branchesCons C79.solvedBranch (
    History.branchesCons C80.solvedBranch (
    History.branchesCons C81.solvedBranch (
    History.branchesCons C84.solvedBranch (
    History.branchesCons C85.solvedBranch (
    History.branchesCons C86.solvedBranch (
    History.branchesCons C103.solvedBranch (
    History.branchesCons C104.solvedBranch (
    History.branchesCons C105.solvedBranch (
    History.branchesCons C108.solvedBranch (
    History.branchesCons C109.solvedBranch (
    History.branchesCons C110.solvedBranch (
    History.branchesCons C118.solvedBranch (
    History.branchesCons C119.solvedBranch (
    History.branchesCons C120.solvedBranch (
    History.branchesCons C128.solvedBranch (
    History.branchesCons C129.solvedBranch (
    History.branchesCons C130.solvedBranch (
    History.branchesCons C133.solvedBranch (
    History.branchesCons C138.solvedBranch (
    History.branchesCons C139.solvedBranch (
    History.branchesCons C140.solvedBranch (
    History.branchesCons C148.solvedBranch (
    History.branchesCons C149.solvedBranch (
    History.branchesCons C150.solvedBranch (
    History.branchesCons C153.solvedBranch (
    History.branchesCons C154.solvedBranch (
    History.branchesCons C155.solvedBranch (
    History.branchesCons C163.solvedBranch (
    History.branchesCons C164.solvedBranch (
    History.branchesCons C165.solvedBranch (
    History.branchesCons C168.solvedBranch (
    History.branchesCons C173.solvedBranch (
    History.branchesCons C174.solvedBranch (
    History.branchesCons C175.solvedBranch (
    History.branchesCons C183.solvedBranch (
    History.branchesCons C184.solvedBranch (
    History.branchesCons C185.solvedBranch (
    History.branchesCons C188.solvedBranch (
    History.branchesCons C189.solvedBranch (
    History.branchesCons C190.solvedBranch (
    History.branchesCons C198.solvedBranch (
    History.branchesCons C199.solvedBranch (
    History.branchesCons C200.solvedBranch (
    History.branchesCons C203.solvedBranch (
    History.branchesCons C204.solvedBranch (
    History.branchesCons C205.solvedBranch (
    History.branchesCons C215.solvedBranch (
    History.branchesCons C259.solvedBranch (
    History.branchesCons C260.solvedBranch (
    History.branchesCons C261.solvedBranch (
    History.branchesCons C269.solvedBranch (
    History.branchesCons C270.solvedBranch (
    History.branchesCons C271.solvedBranch (
    History.branchesCons C274.solvedBranch (
    History.branchesCons C275.solvedBranch (
    History.branchesCons C276.solvedBranch (
    History.branchesCons C284.solvedBranch (
    History.branchesCons C285.solvedBranch (
    History.branchesCons C286.solvedBranch (
    History.branchesCons C289.solvedBranch (
    History.branchesCons C314.solvedBranch (
    History.branchesCons C315.solvedBranch (
    History.branchesCons C318.solvedBranch (
    History.branchesCons C319.solvedBranch (
    History.branchesCons C320.solvedBranch (
    History.branchesCons C327.solvedBranch (
    History.branchesCons C328.solvedBranch (
    History.branchesCons C329.solvedBranch (
    History.branchesCons C337.solvedBranch (
    History.branchesCons C338.solvedBranch (
    History.branchesCons C339.solvedBranch (
    History.branchesCons C342.solvedBranch (
    History.branchesCons C348.solvedBranch (
    History.branchesCons C355.solvedBranch (
    History.branchesCons C356.solvedBranch (
    History.branchesCons C357.solvedBranch (
    History.branchesCons C365.solvedBranch (
    History.branchesCons C366.solvedBranch (
    History.branchesCons C367.solvedBranch (
    History.branchesCons C370.solvedBranch (
    History.branchesCons C371.solvedBranch (
    History.branchesCons C372.solvedBranch (
    History.branchesCons C380.solvedBranch (
    History.branchesCons C381.solvedBranch (
    History.branchesCons C382.solvedBranch (
    History.branchesCons C385.solvedBranch (
    History.branchesCons C399.solvedBranch (
    History.branchesCons C441.solvedBranch (
    History.branchesCons C442.solvedBranch (
    History.branchesCons C448.solvedBranch (
    History.branchesCons C449.solvedBranch (
    History.branchesCons C450.solvedBranch (
    History.branchesCons C453.solvedBranch (
    History.branchesCons C454.solvedBranch (
    History.branchesNil checkpoint.state))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem interval : ∀ q i, 0 ≤ i → i < 455 → q ∉ seed →
    FirstRead (fun j => (Langton.run (init (ofCells seed)) j).pos) q i →
    Branch (Langton.run (init (ofCells seed)) i) q :=
  (History.extend started reached complete traceEq past covered branches).2

theorem highway (q : Cell) (i : Nat) (lower : 0 ≤ i) (upper : i < 455)
    (fresh : q ∉ seed)
    (hit : FirstRead (fun j => (Langton.run (init (ofCells seed)) j).pos) q i) :
    StandardHighway (init (addCell (ofCells seed) q)) :=
  highwayOfEarly fresh hit (interval q i lower upper fresh hit)

#print axioms interval
#print axioms highway

end Langton.Cai7.T0
