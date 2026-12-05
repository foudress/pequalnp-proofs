import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143054_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143054_aux

theorem PEqualNP.Outside.L_meta_143054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15597806 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143054_aux.witness, PEqualNP.Outside.L_meta_143054_aux.basis, by decide, ?_⟩
  decide +kernel
