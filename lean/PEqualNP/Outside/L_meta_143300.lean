import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143300_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143300_aux

theorem PEqualNP.Outside.L_meta_143300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988952853103616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143300_aux.witness, PEqualNP.Outside.L_meta_143300_aux.basis, by decide, ?_⟩
  decide +kernel
