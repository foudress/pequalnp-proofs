import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159230_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159230_aux

theorem PEqualNP.Outside.L_meta_159230 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741866096317781 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159230_aux.witness, PEqualNP.Outside.L_meta_159230_aux.basis, by decide, ?_⟩
  decide +kernel
