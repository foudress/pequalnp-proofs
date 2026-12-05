import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143391_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143391_aux

theorem PEqualNP.Outside.L_meta_143391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3399952805081907199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_143391_aux.witness, PEqualNP.Outside.L_meta_143391_aux.basis, by decide, ?_⟩
  decide +kernel
