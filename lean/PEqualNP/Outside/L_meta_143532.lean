import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143532_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143532_aux

theorem PEqualNP.Outside.L_meta_143532 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (41120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143532_aux.witness, PEqualNP.Outside.L_meta_143532_aux.basis, by decide, ?_⟩
  decide +kernel
