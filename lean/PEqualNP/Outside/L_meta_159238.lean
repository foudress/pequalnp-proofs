import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [12, 4]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159238_aux

theorem PEqualNP.Outside.L_meta_159238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17338858569581854720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159238_aux.witness, PEqualNP.Outside.L_meta_159238_aux.basis, by decide, ?_⟩
  decide +kernel
