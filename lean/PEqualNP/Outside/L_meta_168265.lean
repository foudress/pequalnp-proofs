import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168265_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168265_aux

theorem PEqualNP.Outside.L_meta_168265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361695349351710720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168265_aux.witness, PEqualNP.Outside.L_meta_168265_aux.basis, by decide, ?_⟩
  decide +kernel
