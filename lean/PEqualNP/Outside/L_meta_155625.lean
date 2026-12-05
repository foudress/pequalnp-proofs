import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155625_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155625_aux

theorem PEqualNP.Outside.L_meta_155625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635035471872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_155625_aux.witness, PEqualNP.Outside.L_meta_155625_aux.basis, by decide, ?_⟩
  decide +kernel
