import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171295_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171295_aux

theorem PEqualNP.Outside.L_meta_171295 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (847736417026047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171295_aux.witness, PEqualNP.Outside.L_meta_171295_aux.basis, by decide, ?_⟩
  decide +kernel
