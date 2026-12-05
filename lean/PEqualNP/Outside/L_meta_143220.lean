import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143220_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143220_aux

theorem PEqualNP.Outside.L_meta_143220 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1970632053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143220_aux.witness, PEqualNP.Outside.L_meta_143220_aux.basis, by decide, ?_⟩
  decide +kernel
