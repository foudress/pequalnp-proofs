import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143098_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 1]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143098_aux

theorem PEqualNP.Outside.L_meta_143098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072245467975044300 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143098_aux.witness, PEqualNP.Outside.L_meta_143098_aux.basis, by decide, ?_⟩
  decide +kernel
