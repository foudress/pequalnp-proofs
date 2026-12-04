import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140320_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 3]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140320_aux

theorem PEqualNP.Outside.L_meta_140320 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250071364765024000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140320_aux.witness, PEqualNP.Outside.L_meta_140320_aux.basis, by decide, ?_⟩
  decide +kernel
