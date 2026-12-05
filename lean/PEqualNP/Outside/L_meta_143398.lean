import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143398_aux

theorem PEqualNP.Outside.L_meta_143398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395263262608589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143398_aux.witness, PEqualNP.Outside.L_meta_143398_aux.basis, by decide, ?_⟩
  decide +kernel
