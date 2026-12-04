import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147217_aux

theorem PEqualNP.Outside.L_meta_147217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557501532067211818 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147217_aux.witness, PEqualNP.Outside.L_meta_147217_aux.basis, by decide, ?_⟩
  decide +kernel
