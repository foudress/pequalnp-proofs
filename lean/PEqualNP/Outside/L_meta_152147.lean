import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152147_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 10]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152147_aux

theorem PEqualNP.Outside.L_meta_152147 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446473640841054730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_152147_aux.witness, PEqualNP.Outside.L_meta_152147_aux.basis, by decide, ?_⟩
  decide +kernel
