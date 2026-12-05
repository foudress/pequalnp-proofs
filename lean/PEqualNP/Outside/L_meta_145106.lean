import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145106_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145106_aux

theorem PEqualNP.Outside.L_meta_145106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (88305875046480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145106_aux.witness, PEqualNP.Outside.L_meta_145106_aux.basis, by decide, ?_⟩
  decide +kernel
