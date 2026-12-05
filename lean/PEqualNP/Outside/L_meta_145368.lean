import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145368_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 3]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145368_aux

theorem PEqualNP.Outside.L_meta_145368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16861663925777771008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145368_aux.witness, PEqualNP.Outside.L_meta_145368_aux.basis, by decide, ?_⟩
  decide +kernel
