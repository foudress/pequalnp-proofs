import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151249_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151249_aux

theorem PEqualNP.Outside.L_meta_151249 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (792364149779005525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151249_aux.witness, PEqualNP.Outside.L_meta_151249_aux.basis, by decide, ?_⟩
  decide +kernel
