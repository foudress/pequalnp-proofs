import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143034_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143034_aux

theorem PEqualNP.Outside.L_meta_143034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027807484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143034_aux.witness, PEqualNP.Outside.L_meta_143034_aux.basis, by decide, ?_⟩
  decide +kernel
