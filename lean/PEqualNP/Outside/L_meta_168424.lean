import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [11, 1]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168424_aux

theorem PEqualNP.Outside.L_meta_168424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308711095500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168424_aux.witness, PEqualNP.Outside.L_meta_168424_aux.basis, by decide, ?_⟩
  decide +kernel
