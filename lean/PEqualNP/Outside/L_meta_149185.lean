import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149185_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149185_aux

theorem PEqualNP.Outside.L_meta_149185 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102595804974927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149185_aux.witness, PEqualNP.Outside.L_meta_149185_aux.basis, by decide, ?_⟩
  decide +kernel
