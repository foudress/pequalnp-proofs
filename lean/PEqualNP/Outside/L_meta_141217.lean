import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141217_aux

theorem PEqualNP.Outside.L_meta_141217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629700416936869888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141217_aux.witness, PEqualNP.Outside.L_meta_141217_aux.basis, by decide, ?_⟩
  decide +kernel
