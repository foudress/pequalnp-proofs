import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [12, 5]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165464_aux

theorem PEqualNP.Outside.L_meta_165464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5859464590185725952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165464_aux.witness, PEqualNP.Outside.L_meta_165464_aux.basis, by decide, ?_⟩
  decide +kernel
