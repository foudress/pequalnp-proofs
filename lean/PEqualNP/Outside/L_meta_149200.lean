import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149200_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149200_aux

theorem PEqualNP.Outside.L_meta_149200 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361695345173790720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149200_aux.witness, PEqualNP.Outside.L_meta_149200_aux.basis, by decide, ?_⟩
  decide +kernel
