import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143701_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143701_aux

theorem PEqualNP.Outside.L_meta_143701 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982324887093248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143701_aux.witness, PEqualNP.Outside.L_meta_143701_aux.basis, by decide, ?_⟩
  decide +kernel
