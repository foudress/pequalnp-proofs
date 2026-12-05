import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159392_aux

theorem PEqualNP.Outside.L_meta_159392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655631742971791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159392_aux.witness, PEqualNP.Outside.L_meta_159392_aux.basis, by decide, ?_⟩
  decide +kernel
