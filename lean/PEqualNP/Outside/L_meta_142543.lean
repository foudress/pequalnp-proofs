import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142543_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142543_aux

theorem PEqualNP.Outside.L_meta_142543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616953451574067200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142543_aux.witness, PEqualNP.Outside.L_meta_142543_aux.basis, by decide, ?_⟩
  decide +kernel
